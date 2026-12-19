/-
  Private changes of coordinates and a normal form for actual
  certificate counts of arbitrary affine decision lists.
-/
import Fibers
set_option autoImplicit false
namespace AffineCount
variable {X A : Type} [Space X] [Space A] {d : Nat}

theorem weight_pair {f g j k : V d → Bool}
    (h : ∀ z, (f z).toNat + (g z).toNat = (j z).toNat + (k z).toNat) :
    weight d f + weight d g = weight d j + weight d k := by
  induction d with
  | zero => exact h nil
  | succ d ih =>
    have p (b : Bool) := ih (f:=fun z => f (put b z)) (g:=fun z => g (put b z))
                          (j:=fun z => j (put b z)) (k:=fun z => k (put b z))
                          (fun z => h (put b z))
    have p0 := p false
    have p1 := p true
    simp only [weight]
    omega

/-- If an affine test depends on the private variables, each answer
    can be treated as a coordinate, preserving the sum over the cube. -/
inductive Split : {d : Nat} → (X × V d → Bool) → Prop
  | publicCase {d} {g : X × V d → Bool} (a : X → Bool) (ha : Aff a)
      (fixed : ∀ x v, g (x,v) = a x) : Split g
  | privateCase {d} {g : X × V (d+1) → Bool}
      (s : Bool → X × V d → V (d+1))
      (hs : ∀ b, Aff (s b)) (read : ∀ b x v, g (x,s b (x,v)) = b)
      (mass : ∀ (x : X) (f : V (d+1) → Bool), weight (d+1) f =
        weight d (fun v => f (s false (x,v))) + weight d (fun v => f (s true (x,v)))) :
      Split g

theorem splitTest {g : X × V d → Bool} (hg : Aff g) : Split g := by
  induction d with
  | zero =>
    exact .publicCase _ (hg.pre (aId.pair (aConst nil))) (fun x v => by rw [nil_unique v])
  | succ d ih =>
    by_cases h : ∀ z, g (insertB false z) = g (insertB true z)
    · have eq (x : X) (v : V (d+1)) :
          g (x,v) = g (insertB false (x,rest v)) := by
        have e : g (x,v) = g (insertB (v 0) (x,rest v)) := by simp [insertB]
        rw [e]
        cases v 0 with
        | false => rfl
        | true => exact (h _).symm
      cases ih (hg.pre (aInsert false)) with
      | publicCase a ha he =>
        exact .publicCase a ha (fun x v => (eq x v).trans (he x (rest v)))
      | @privateCase k _ s hs hr hm =>
        let t : Bool → X × V (k+1) → V (k+2) :=
          fun b z => put (z.2 0) (s b (z.1,rest z.2))
        refine .privateCase t ?_ ?_ ?_
        · intro b
          exact (aSnd.atBit 0).putBit ((hs b).pre (aFst.pair aSnd.tail))
        · intro b x v
          rw [eq]; simp only [t,rest_put]
          exact hr b x (rest v)
        · intro x f
          rw [weight]
          rw [hm x (fun z => f (put false z)),hm x (fun z => f (put true z))]
          simp only [weight,t,put_zero,rest_put]
          omega
    · obtain ⟨w,hw⟩ := Classical.not_forall.mp h
      let u := fun z => g (insertB false z)
      let s := fun (b : Bool) (z : X × V d) => put (b ^^ u z) z.2
      refine .privateCase s ?_ ?_ ?_
      · intro b
        exact ((aConst b).add (hg.pre (aInsert false))).putBit aSnd
      · intro b x v
        have e := DiffAt hg (x,v) w
        have e' : (g (insertB false w) ^^ g (insertB true w)) = true := by
          revert hw; cases g (insertB false w) <;> cases g (insertB true w) <;> decide
        rw [e'] at e
        change g (insertB (b ^^ g (insertB false (x,v))) (x,v)) = b
        cases b <;> cases hz : g (insertB false (x,v)) <;> simp_all
      · intro x f
        rw [weight]
        apply weight_pair
        intro z
        dsimp only [s]
        cases u (x,z) <;> simp [Nat.add_comm]

inductive Leaf : Nat → (X → Nat) → Prop
  | endpoint (d : Nat) {a : X → Bool} (ha : Aff a) :
      Leaf d (fun x => (a x).toNat * 2^d)
  | half (d : Nat) : Leaf (d+1) (fun _ => 2^d)

def count (d : Nat) (f : X × V d → Bool) (x : X) : Nat :=
  weight d (fun z => f (x,z))

theorem leaf {g : X × V d → Bool} (hg : Aff g) : Leaf d (count d g) := by
  cases splitTest hg with
  | @publicCase d _ a ha he =>
    have e : count d g = fun x => (a x).toNat * 2^d := by
      funext x; simp [count,he,weight_const]
    rw [e]; exact .endpoint d ha
  | @privateCase k g s _ hr hm =>
    have e : count (k+1) g = fun _ => 2^k := by
      funext x
      rw [count,hm x]
      simp [hr,weight_const]
    rw [e]; exact .half k

inductive Form : Nat → (X → Nat) → Prop
  | stop {d f} (h : Leaf d f) : Form d f
  | test {d f r} {g : X → Bool} (hg : Aff g) (h : Leaf d f) (tail : Form d r) :
      Form d (fun x => if g x then f x else r x)
  | takeHalf {d f r} (h : Leaf d f) (tail : Form d r) :
      Form (d+1) (fun x => f x + r x)

theorem normal {f : A → Bool} (hf : Flag f) (d : Nat) {t : X × V d → A} (ht : Aff t) :
    Form d (count d (fun z => f (t z))) := by
  induction hf generalizing d with
  | last h => exact .stop (leaf (h.pre ht))
  | @branch g a f hg ha _ ih =>
    cases splitTest (hg.pre ht) with
    | @publicCase d _ b hb he =>
      have e : count d (fun z => if g (t z) then a (t z) else f (t z)) =
          fun x => if b x then count d (fun z => a (t z)) x else
                               count d (fun z => f (t z)) x := by
        funext x
        unfold count
        cases h : b x <;> simp [he,h]
      rw [e]
      exact .test hb (leaf (ha.pre ht)) (ih d ht)
    | @privateCase k _ s hs hr hm =>
      let p := fun b (z : X × V k) => t (z.1,s b z)
      have hp : ∀ b, Aff (p b) := fun b => ht.pre (aFst.pair (hs b))
      have e : count (k+1) (fun z => if g (t z) then a (t z) else f (t z)) =
          fun x => count k (fun z => a (p true z)) x + count k (fun z => f (p false z)) x := by
        funext x
        unfold count
        rw [hm x]
        simp [hr,p,Nat.add_comm]
      rw [e]
      exact .takeHalf (leaf (ha.pre (hp true))) (ih k (hp false))

theorem form_count {f : X × V d → Bool} (hf : Flag f) :
    Form d (count d f) := normal hf d aId

theorem Leaf.bound {f : X → Nat} (h : Leaf d f) (x : X) : f x ≤ 2^d := by
  cases h with
  | @endpoint k a ha => dsimp; cases a x <;> simp
  | half k => dsimp only; rw [Nat.pow_succ]; omega

theorem Form.bound {f : X → Nat} (h : Form d f) (x : X) : f x ≤ 2^d := by
  induction h with
  | stop h => exact h.bound x
  | test hg h _ ih =>
    dsimp only
    split
    · exact h.bound x
    · exact ih
  | takeHalf h _ ih =>
    have := h.bound x
    dsimp only; rw [Nat.pow_succ]; omega

#print axioms AffineCount.form_count
end AffineCount
