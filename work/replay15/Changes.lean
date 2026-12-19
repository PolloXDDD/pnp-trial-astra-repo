/-
  Consecutive changes of a Boolean counting predicate and the two
  translations of a half interval. The value at the full count is included.
-/
import Counts
set_option autoImplicit false
namespace AffineCount

variable {X : Type} [Space X] {d : Nat}

def edge (q : Nat → Bool) (i : Nat) := q i ^^ q (i+1)
def changes (d : Nat) (q : X → Nat → Bool) : X × V d → Bool :=
  fun z => edge (q z.1) (val d z.2)
def variation (q : X → Nat → Bool) (f : X → Nat) : X → Bool :=
  fun x => q x 0 ^^ q x (f x)

theorem val_surject (i : Nat) (hi : i < 2^d) : ∃ z : V d, val d z = i := by
  induction d generalizing i with
  | zero => refine ⟨nil,?_⟩; simp [val]; simp at hi; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    by_cases h : i < 2^k
    · obtain ⟨v,e⟩ := ih i h
      exact ⟨put false v,by simp [e]⟩
    · obtain ⟨v,e⟩ := ih (i-2^k) (by omega)
      refine ⟨put true v,?_⟩
      simp [e]; omega

theorem no_change (q : Nat → Bool) (h : ∀ v, edge q (val d v) = false)
    (j : Nat) (hj : j ≤ 2^d) : q j = q 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨v,hv⟩ := val_surject j hj
    have e := h v
    rw [hv,edge] at e
    have he : q (j+1) = q j := by
      revert e; cases q j <;> cases q (j+1) <;> decide
    exact he.trans (ih (by omega))

theorem edge_telescope (d : Nat) (q : Nat → Bool) :
    parity d (fun v => edge q (val d v)) = (q 0 ^^ q (2^d)) := by
  induction d generalizing q with
  | zero => simp [parity,val,edge]
  | succ k ih =>
    rw [parity]
    simp only [val_put,Bool.toNat_false,Bool.toNat_true,Nat.zero_mul,Nat.zero_add,Nat.one_mul]
    have shifted := ih (fun i => q (2^k+i))
    simp only [edge,← Nat.add_assoc,Nat.add_zero] at shifted
    rw [ih]
    unfold edge
    rw [shifted,Nat.pow_succ,Nat.mul_two]
    exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c)) _ _ _

theorem half_edges (d : Nat) (q : Nat → Bool) :
    parity (d+1) (fun v => edge q (val (d+1) v) && !v 0) =
    (q 0 ^^ q (2^d)) := by
  rw [parity]; simp [edge_telescope]

theorem quarter_edges (d : Nat) (q : Nat → Bool) :
    parity (d+2) (fun v => edge q (val (d+2) v) && (!v 0 && !v (Fin.succ 0))) =
    (q 0 ^^ q (2^d)) := by
  rw [parity]
  simp only [put_zero,put_succ,Bool.not_false,Bool.true_and,Bool.not_true,Bool.false_and,
    Bool.and_false,parity_zero,Bool.xor_false,val_put,Bool.toNat_false,Nat.zero_mul,Nat.zero_add]
  exact half_edges d q

/-- m selects the translated interval, k its complement, l indicates
    indices before the interval on the complement. -/
structure Shift (d : Nat) (o : X → Nat) where
  m : X × V d → V (d+1)
  k : X × V (d+1) → Bool
  l : X × V (d+1) → Bool
  hm : Aff m
  hk : Aff k
  hl : Aff l
  translate : ∀ x v, val (d+1) (m (x,v)) = o x + val d v
  inside : ∀ x v, k (x,m (x,v)) = false
  prior : ∀ (q : X → Nat → Bool), ∀ x,
     Integral (fun z => k z && changes (d+1) q z) l x = variation q o x

def outerShift (d : Nat) {a : X → Bool} (ha : Aff a) :
    Shift d (fun x => (a x).toNat * 2^d) where
  m := fun z => put (a z.1) z.2
  k := fun z => z.2 0 ^^ a z.1
  l := fun z => a z.1
  hm := (ha.pre aFst).putBit aSnd
  hk := (aSnd.atBit 0).add (ha.pre aFst)
  hl := ha.pre aFst
  translate := by intro x v; rw [val_put]
  inside := by intro x v; simp
  prior := by
    intro q x
    unfold Integral variation changes
    dsimp only
    cases e : a x
    · simp
    · have e' : ∀ b t : Bool, (((b ^^ true) && t) && true) = (t && !b) := by decide
      simp only [e',Bool.toNat_true,Nat.one_mul]
      exact half_edges d (q x)

def middleShift (d : Nat) : Shift (X:=X) (d+1) (fun _ => 2^d) where
  m := fun z => put (z.2 0) (put (!z.2 0) (rest z.2))
  k := fun z => !(z.2 0 ^^ z.2 (Fin.succ 0))
  l := fun z => !z.2 0
  hm := (aSnd.atBit 0).putBit ((aSnd.atBit 0).flip.putBit aSnd.tail)
  hk := ((aSnd.atBit 0).add (aSnd.atBit (Fin.succ 0))).flip
  hl := (aSnd.atBit 0).flip
  translate := by
    intro x v
    dsimp only
    rw [val_put,val_put,val.eq_2 d v,Nat.pow_succ]
    cases v 0 <;> simp <;> omega
  inside := by intro x v; simp only [put_succ,put_zero]; cases v 0 <;> rfl
  prior := by
    intro q x
    unfold Integral variation changes
    have h : ∀ a b t : Bool, ((!(a ^^ b) && t) && !a) = (t && (!a && !b)) := by decide
    simp only [h]
    exact quarter_edges d (q x)

theorem has_shift {o : X → Nat} (h : Leaf d o) : Nonempty (Shift d o) := by
  cases h with
  | endpoint k ha => exact ⟨outerShift _ ha⟩
  | half k => exact ⟨middleShift k⟩

def translateQ (q : X → Nat → Bool) (o : X → Nat) : X → Nat → Bool :=
  fun x j => q x (o x + j)

theorem change_eq {o : X → Nat} (s : Shift d o) (q : X → Nat → Bool)
    (z : X × V d) :
    changes d (translateQ q o) z = changes (d+1) q (z.1,s.m z) := by
  rcases z with ⟨x,v⟩
  unfold changes translateQ edge
  dsimp only
  rw [s.translate x v]
  simp [Nat.add_assoc]

theorem translated_flat {o : X → Nat} (s : Shift d o) {q : X → Nat → Bool}
    (h : Flat (changes (d+1) q)) : Flat (changes d (translateQ q o)) := by
  have e : changes d (translateQ q o) =
      fun z => changes (d+1) q (z.1,s.m z) := funext (change_eq s q)
  rw [e]
  exact h.pre (aFst.pair s.hm)

#print axioms AffineCount.translated_flat
end AffineCount
