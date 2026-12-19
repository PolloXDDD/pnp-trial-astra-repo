/-
  Necessity and equivalence in the affine-count characterization.
  A failure on any change set is witnessed by just four public bits.
-/
import Eliminate
import Closure
import FourBits
set_option autoImplicit false
namespace AffineCount

variable {X : Type} [Space X] {d : Nat}

/-- The integer whose bits are the affine functions w(x), plus
    one more bit f(x). A private flag selects each binary place. -/
theorem dyadic {w : X → V d} {f : X → Bool} (hw : Aff w) (hf : Flag f) :
    ∃ t : X × V d → Bool, Flag t ∧
      ∀ x, count d t x = val d (w x) + (f x).toNat := by
  induction d with
  | zero =>
    exact ⟨_,hf.pre aFst,fun x => by simp [count,weight,val]⟩
  | succ k ih =>
    obtain ⟨t,ht,he⟩ := ih hw.tail
    refine ⟨_,Flag.branch (aSnd.atBit 0) ((hw.atBit 0).pre aFst)
      (ht.pre (aFst.pair aSnd.tail)),?_⟩
    intro x
    rw [count,weight]
    simp only [put_zero, Bool.false_eq_true, if_false, if_true,rest_put,weight_const]
    have e := he x
    unfold count at e
    rw [e,val]
    omega

theorem both_flag : Flag both := by
  have h := Flag.branch (g:=@Prod.fst Bool Bool) aFst aSnd (.last (aConst false))
  have e : both = fun z => if z.1 then z.2 else false := by
    funext ⟨a,b⟩; cases a <;> rfl
  rw [e]; exact h

theorem correct_bit (B : Two → Bool) :
    ∃ c : Bool, Aff (fun u => (B u ^^ (active u && c)) ^^ both u) := by
  refine ⟨!(B ff ^^ B ft ^^ B tf ^^ B tt),pair_affine _ ?_⟩
  have e : ∀ a b c d : Bool,
      let v := !(a ^^ b ^^ c ^^ d)
      ((d ^^ (active tt && v)) ^^ both tt) =
        tri ((a ^^ (active ff && v)) ^^ both ff)
            ((b ^^ (active ft && v)) ^^ both ft)
            ((c ^^ (active tf && v)) ^^ both tf) := by decide
  exact e _ _ _ _

theorem adjust (q : Nat → Bool) (i : Nat) (c z : Bool) :
    (q (i + (z ^^ c).toNat) ^^ (q i ^^ (edge q i && c) ^^ (!edge q i))) =
      ((!edge q i) || z) := by
  cases c <;> cases z <;>
    simp only [edge,Bool.toNat_true,Bool.toNat_false,Bool.false_xor,Bool.true_xor,
      Bool.not_true,Bool.not_false,Nat.add_zero] <;>
    cases q i <;> cases q (i+1) <;> rfl

theorem witness (q : Nat → Bool) (h : ¬ Flat (fun v => edge q (val d v))) :
    ∃ t : Four × V d → Bool, Flag t ∧ ¬Flag (fun x => q (count d t x)) := by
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
  obtain ⟨t,ht,he⟩ := dyadic ((plane_vec a b c).pre (aFst (Y:=Two)))
    ((both_flag.pre aSnd).add (aConst v))
  refine ⟨t,ht,?_⟩
  intro hp
  have hj := hp.add (hv.pre (aFst (Y:=Two)))
  apply core_obstruction
  have eq : (fun x : Four => q (count d t x) ^^
      (q (val d (w x.1)) ^^ (active x.1 && v) ^^ both x.1)) = core := by
    funext ⟨u,z⟩
    dsimp only [core]
    rw [he]
    have hu := adjust q (val d (w u)) v (both z)
    rw [act] at hu
    have e : (!active u) = both u := by simp [active]
    rw [e] at hu
    exact hu
  rw [← eq]; exact hj

/-- A four-bit test is already necessary and sufficient for preservation
    on all public cubes, in the affine decision list formulation. -/
theorem classification (q : Nat → Bool) (d : Nat) :
    Flat (fun v => edge q (val d v)) ↔
    (∀ t : Four × V d → Bool, Flag t → Flag (fun x => q (count d t x))) := by
  constructor
  · exact fun h _ ht => preserves q h ht
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,ht,he⟩ := witness q hn
    exact he (h t ht)

/-- In this statement an arbitrary Boolean family of public variables
    is allowed, including infinitely many coordinates in the API. -/
theorem all_spaces (q : Nat → Bool) (d : Nat) :
    Flat (fun v => edge q (val d v)) ↔
    (∀ (Y : Type) [Space Y] [Nonempty Y] (t : Y × V d → Bool),
      Flag t → Flag (fun x => q (count d t x))) := by
  constructor
  · intro h Y _ _ t ht
    exact preserves q h ht
  · intro h
    exact (classification q d).mpr (h Four)

#print axioms AffineCount.witness
#print axioms AffineCount.classification
#print axioms AffineCount.all_spaces
end AffineCount
