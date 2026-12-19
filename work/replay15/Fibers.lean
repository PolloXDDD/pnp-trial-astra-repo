/-
  Eliminating binary variables from affine systems.
  The parity of the fiber size is constant on the projection, and
  integration of an affine bit over nonempty fibers gives an affine bit.
-/
import BooleanSpace
set_option autoImplicit false
namespace AffineCount

variable {X : Type} [Space X] {d : Nat}

def insertB (b : Bool) (z : X × V d) : X × V (d+1) := (z.1, put b z.2)

theorem aInsert (b : Bool) : Aff (insertB (X:=X) (d:=d) b) :=
  aFst.pair ((aConst b).putBit aSnd)

theorem aChoose {p : X × V d → Bool} (h : Aff p) :
    Aff (fun z => insertB (p z) z) := aFst.pair (h.putBit aSnd)

theorem aLayout :
    Aff (fun z : (X × V d) × Bool => insertB z.2 z.1) :=
  (aFst.pre aFst).pair (aSnd.putBit (aSnd.pre aFst))

theorem DiffAt {g : X × V (d+1) → Bool} (hg : Aff g) (a b : X × V d) :
    (g (insertB false a) ^^ g (insertB true a)) =
    (g (insertB false b) ^^ g (insertB true b)) :=
  (hg.pre aLayout).diff a b false true

theorem pivot {D : X × V (d+1) → Bool} (hd : Flat D) :
    (∀ z, D (insertB false z) = D (insertB true z)) ∨
    (∃ p : X × V d → Bool, Aff p ∧ ∀ z b, D (insertB b z) → b = p z) := by
  induction hd with
  | full => exact Or.inl (by intros; rfl)
  | @cut g D hg _ ih =>
    by_cases hc : ∀ z, g (insertB false z) = g (insertB true z)
    · cases ih with
      | inl hi =>
        left; intro z; dsimp only; rw [hc,hi]
      | inr hi =>
        obtain ⟨p,hp,he⟩ := hi
        exact .inr ⟨p,hp,fun z b h => he z b (Bool.and_eq_true _ _ |>.mp h).2⟩
    · have : ∃ z, g (insertB false z) ≠ g (insertB true z) :=
        Classical.not_forall.mp hc
      obtain ⟨t,ht⟩ := this
      right
      refine ⟨fun z => !g (insertB false z), (hg.pre (aInsert false)).flip, ?_⟩
      intro z b h
      have e := DiffAt hg z t
      have neq : (g (insertB false t) ^^ g (insertB true t)) = true := by
        revert ht
        cases g (insertB false t) <;> cases g (insertB true t) <;> decide
      rw [neq] at e
      have fe := (Bool.and_eq_true _ _).mp h |>.1
      dsimp only
      cases b
      · rw [fe]; rfl
      · rw [fe] at e; cases h0 : g (insertB false z) <;> simp_all

theorem one_bit {D : X × V (d+1) → Bool} (hd : Flat D) :
    ∃ T : X × V d → Bool, Flat T ∧
       ((∀ z b, D (insertB b z) = T z) ∨
        (∃ p : X × V d → Bool, Aff p ∧
            ∀ z b, D (insertB b z) = (T z && (b == p z)))) := by
  rcases pivot hd with (hf|⟨p,hp,hu⟩)
  · refine ⟨_,hd.pre (aInsert false),.inl ?_⟩
    intro z b; cases b with
    | false => rfl
    | true => exact (hf z).symm
  · refine ⟨_,hd.pre (aChoose hp),.inr ⟨p,hp,?_⟩⟩
    intro z b
    by_cases h : b = p z
    · subst b; simp
    · have : D (insertB b z) = false := Bool.eq_false_iff.mpr (fun hd => h (hu z b hd))
      simp [this,h]

theorem sum_pair (f : V (d+1) → Bool) :
    parity (d+1) f =
      parity d (fun z => f (put false z) ^^ f (put true z)) := by
  rw [parity_add,parity]

def Integral (D a : X × V d → Bool) (x : X) : Bool :=
  parity d (fun z => D (x,z) && a (x,z))

omit [Space X] in
theorem splitting (D a : X × V (d+1) → Bool) (x : X) :
    Integral D a x =
      parity d (fun z => (D (insertB false (x,z)) && a (insertB false (x,z))) ^^
                         (D (insertB true (x,z)) && a (insertB true (x,z)))) :=
  sum_pair _

theorem integrate [Nonempty X] {D : X × V d → Bool} (hd : Flat D) :
    ∃ Q : X → Bool, Flat Q ∧
      (∀ x, Q x ↔ ∃ v, D (x,v)) ∧
      (∃ c : Bool, ∀ x, Q x → parity d (fun z => D (x,z)) = c) ∧
      (∀ a, Aff a → ∃ g : X → Bool, Aff g ∧ ∀ x, Q x → Integral D a x = g x) := by
  induction d with
  | zero =>
    refine ⟨_,hd.pre (aId.pair (aConst nil)),?_,⟨true,?_⟩,?_⟩
    · intro x
      exact ⟨fun h => ⟨nil,h⟩,fun ⟨v,h⟩ => by rw [nil_unique v] at h; exact h⟩
    · intro x hx; exact hx
    · intro a ha
      refine ⟨_,ha.pre (aId.pair (aConst nil)),?_⟩
      intro x hx
      change D (x,nil) = true at hx
      simp [Integral,parity,hx]
  | succ d ih =>
    obtain ⟨T,ht,hcase⟩ := one_bit hd
    obtain ⟨Q,hq,hs,⟨c,hc⟩,hInt⟩ := ih ht
    have e : ∀ x, Q x ↔ ∃ v, D (x,v) := by
      intro x
      rw [hs]
      constructor
      · rintro ⟨v,hv⟩
        rcases hcase with (free|⟨p,_,forced⟩)
        · exact ⟨put false v,(free (x,v) false).trans hv⟩
        · refine ⟨put (p (x,v)) v,?_⟩
          change D (insertB (p (x,v)) (x,v)) = true
          rw [forced]; simp [hv]
      · rintro ⟨v,hv⟩
        have hv' : D (insertB (v 0) (x,rest v)) := by simpa [insertB] using hv
        refine ⟨rest v,?_⟩
        rcases hcase with (free|⟨p,_,forced⟩)
        · rw [free] at hv'; exact hv'
        · rw [forced] at hv'; exact (Bool.and_eq_true _ _ |>.mp hv').1
    refine ⟨Q,hq,e,?_⟩
    rcases hcase with (free|⟨p,hp,forced⟩)
    · refine ⟨⟨false,?_⟩,?_⟩
      · intro x _
        rw [sum_pair]
        change parity d (fun z => D (insertB false (x,z)) ^^ D (insertB true (x,z))) = _
        simp [free]
      · intro a ha
        obtain ⟨x0⟩ := ‹Nonempty X›
        let w : X × V d := (x0, zeros d)
        let v := a (insertB false w) ^^ a (insertB true w)
        refine ⟨fun _ => c && v,aConst _,?_⟩
        intro x hx
        rw [splitting]
        have eg : ∀ z, (a (insertB false z) ^^ a (insertB true z)) = v :=
          fun z => DiffAt ha z w
        simp only [free, ← Bool.and_xor_distrib_left,eg]
        cases v <;> simp [hc x hx]
    · refine ⟨⟨c,?_⟩,?_⟩
      · intro x hx
        rw [sum_pair]
        change parity d (fun z => D (insertB false (x,z)) ^^ D (insertB true (x,z))) = _
        have e' : ∀ u b : Bool, ((u && (false == b)) ^^ (u && (true == b))) = u :=
          by decide
        simp only [forced,e']
        exact hc x hx
      · intro a ha
        obtain ⟨g,hg,hi⟩ := hInt _ (ha.pre (aChoose hp))
        refine ⟨g,hg,?_⟩
        intro x hx
        rw [splitting,← hi x hx]
        unfold Integral
        congr 1
        funext z
        rw [forced,forced]
        dsimp only
        cases p (x,z) <;> simp

#print axioms AffineCount.integrate
end AffineCount
