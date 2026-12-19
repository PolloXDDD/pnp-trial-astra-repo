/-
  A raw counterexample using single-bit queries only. A d-bit block
  requires at most 3*d+4 transitions and four public bits. This statement
  strengthens the affine existence theorem in Characterization.lean.
-/
import Machines
set_option autoImplicit false
namespace AffineCount

abbrev Args (d : Nat) := Four × V d
variable {d : Nat}
inductive Bit : (Args d → Bool) → Prop
  | u1 : Bit (fun x => x.1.1.1)
  | u2 : Bit (fun x => x.1.1.2)
  | z1 : Bit (fun x => x.1.2.1)
  | z2 : Bit (fun x => x.1.2.2)
  | y (i : Fin d) : Bit (fun x => x.2 i)

def Literal (p : Machine (Args d)) := ∀ h ∈ p, Bit h.test

theorem literal_nil : Literal ([] : Machine (Args d)) := by intro h; simp

theorem Literal.cons {p : Machine (Args d)} (hp : Literal p) (h : Gate (Args d))
    (hb : Bit h.test) : Literal (h::p) := by
  intro k hk
  rcases List.mem_cons.mp hk with (e|e)
  · rw [e]; exact hb
  · exact hp _ e

theorem bit_aff {g : Args d → Bool} (hg : Bit g) : Aff g := by
  cases hg with
  | u1 => exact (aFst.pre aFst).pre aFst
  | u2 => exact (aSnd.pre aFst).pre aFst
  | z1 => exact (aFst.pre aSnd).pre aFst
  | z2 => exact (aSnd.pre aSnd).pre aFst
  | y i => exact aSnd.atBit i

theorem Literal.valid {p : Machine (Args d)} (hp : Literal p) : Valid p :=
  fun h he => bit_aff (hp h he)

def dropTop (z : Args (d+1)) : Args d := (z.1,rest z.2)

theorem lift_bits {p : Machine (Args d)} (hp : Literal p) : Literal (lift dropTop p) := by
  intro h he
  obtain ⟨g,hg,e⟩ := List.mem_map.mp he
  rw [← e]
  change Bit (fun z => g.test (dropTop z))
  have b := hp g hg
  generalize g.test = v at b ⊢
  cases b with
  | u1 => exact .u1
  | u2 => exact .u2
  | z1 => exact .z1
  | z2 => exact .z2
  | y i => exact .y i.succ

theorem two_toggles {a : Two → Bool} (ha : Aff a)
    {p : Machine (Args d)} (hp : Literal p) :
    ∃ r : Machine (Args d), Literal r ∧ r.length = p.length+2 ∧
      ∀ x, run r x = (run p x ^^ a x.1.1) := by
  let g : Gate (Args d) := ⟨fun z => z.1.1.1,fun b s => s ^^ a (b,false)⟩
  let h : Gate (Args d) := ⟨fun z => z.1.1.2,fun b s => s ^^ (a (false,b) ^^ a ff)⟩
  refine ⟨h::g::p,(hp.cons g .u1).cons h .u2,rfl,?_⟩
  intro x
  let i := x.1.1.1
  let j := x.1.1.2
  have e : tri (i,false) (false,j) ff = x.1.1 := by
    apply Prod.ext
    · exact Space.right _ _
    · exact Space.diag _ _
  have he := ha (i,false) (false,j) ff
  rw [e,tri_bool] at he
  simp only [run,h,g]
  rw [he]
  simp only [i,j,Bool.xor_assoc]

theorem seed (c : Bool) :
    ∃ p : Machine (Args 0), Literal p ∧ p.length = 2 ∧
     ∀ x, run p x = (both x.1.2 ^^ c) := by
  let g : Gate (Args 0) := ⟨fun x => x.1.2.1,fun b _ => b⟩
  let h : Gate (Args 0) := ⟨fun x => x.1.2.2,fun b s => (s && b) ^^ c⟩
  exact ⟨h::g::[],(literal_nil.cons g .z1).cons h .z2,rfl,fun _ => rfl⟩

theorem literal_count {w : Two → V d} (hw : Aff w) (c : Bool)
    {a : Two → Bool} (ha : Aff a) :
    ∃ p : Machine (Args d), Literal p ∧ p.length = 3*d+4 ∧
       ∀ x : Four, weight d (fun y => run p (x,y) ^^ a x.1) =
         val d (w x.1) + (both x.2 ^^ c).toNat := by
  induction d generalizing a with
  | zero =>
    obtain ⟨s,hs,ls,es⟩ := seed c
    obtain ⟨p,hp,lp,ep⟩ := two_toggles ha hs
    refine ⟨p,hp,by omega,?_⟩
    intro x
    rw [weight,ep,es,val,Nat.zero_add]
    have e : ∀ b t : Bool, ((b ^^ t) ^^ t) = b := by decide
    rw [e]
  | succ d ih =>
    obtain ⟨s,hs,ls,es⟩ := ih hw.tail (hw.atBit 0)
    let k : Gate (Args (d+1)) := clear (fun z => z.2 0)
    obtain ⟨p,hp,lp,ep⟩ := two_toggles ((hw.atBit 0).add ha)
       ((lift_bits hs).cons k (.y 0))
    refine ⟨p,hp,?_,?_⟩
    · simp [lift,ls] at lp; omega
    intro x
    have e (b : Bool) (y : V d) : (run p (x,put b y) ^^ a x.1) =
        if b then w x.1 0 else run s (x,y) ^^ w x.1 0 := by
      rw [ep]
      simp only [run,k,clear,put_zero,lift_run,dropTop,rest_put]
      cases b <;> cases w x.1 0 <;> cases a x.1 <;> cases run s (x,y) <;> rfl
    rw [weight]
    simp only [e,Bool.false_eq_true,if_false,if_true,weight_const]
    rw [es x,val]
    omega

theorem literal_witness (q : Nat → Bool) (h : ¬Flat (fun v => edge q (val d v))) :
    ∃ p : Machine (Args d), Literal p ∧ p.length = 3*d+4 ∧
      ¬Computable2 (fun x => q (count d (run p) x)) := by
  obtain ⟨a,b,c,ha,hb,hc,hs⟩ := missing_point h
  let w := plane a b c
  have act : ∀ u, edge q (val d (w u)) = active u := by
    rintro ⟨i,j⟩
    cases i <;> cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hs
  obtain ⟨v,hv⟩ := correct_bit (fun u => q (val d (w u)))
  obtain ⟨p,hp,len,he⟩ := literal_count (plane_vec a b c) v (aConst false)
  have he' (x : Four) : count d (run p) x = val d (w x.1) + (both x.2 ^^ v).toNat := by
    simpa [count,w] using he x
  refine ⟨p,hp,len,?_⟩
  intro H
  have hj := ((flag_iff_machine _).mpr H).add (hv.pre (aFst (Y:=Two)))
  apply core_obstruction
  have eq : (fun x : Four => q (count d (run p) x) ^^
      (q (val d (w x.1)) ^^ (active x.1 && v) ^^ both x.1)) = core := by
    funext ⟨u,z⟩
    dsimp only [core]
    rw [he']
    have hu := adjust q (val d (w u)) v (both z)
    rw [act] at hu
    have e : (!active u) = both u := by simp [active]
    rw [e] at hu
    exact hu
  rw [← eq]; exact hj

theorem sharp_classification (q : Nat → Bool) (d : Nat) :
    Flat (fun v => edge q (val d v)) ↔
    ∀ p : Machine (Args d), Literal p → p.length = 3*d+4 →
       Computable2 (fun x => q (count d (run p) x)) := by
  constructor
  · intro h p hp _
    exact machine_preservation q h p hp.valid
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨p,hp,hl,he⟩ := literal_witness q hn
    exact he (h p hp hl)

#print axioms AffineCount.literal_witness
#print axioms AffineCount.sharp_classification
end AffineCount
