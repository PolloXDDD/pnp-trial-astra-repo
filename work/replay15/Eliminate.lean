/-
  Sufficiency in the count-predicate characterization.
  A predicate may already depend on the public input. The hypotheses
  are affine initial value and an affine set of adjacent changes.
-/
import Changes
set_option autoImplicit false
namespace AffineCount
variable {X : Type} [Space X] [Nonempty X] {d : Nat}

omit [Space X] [Nonempty X] in
theorem integral_empty {D : X × V d → Bool} (a : X × V d → Bool) (x : X)
    (h : ¬ ∃ v, D (x,v)) : Integral D a x = false := by
  have e : ∀ v, D (x,v) = false :=
    fun v => Bool.eq_false_iff.mpr (fun p => h ⟨v,p⟩)
  simp [Integral,e]

omit [Space X] [Nonempty X] in
theorem variation_empty {q : X → Nat → Bool} {f : X → Nat} (x : X)
    (h : ¬ ∃ v, changes d q (x,v)) (hb : f x ≤ 2^d) : variation q f x = false := by
  have e : ∀ v, edge (q x) (val d v) = false :=
    fun v => Bool.eq_false_iff.mpr (fun p => h ⟨v,p⟩)
  simp [variation,no_change (q x) e _ hb]

/- If both halves occur over any public point, every point with
    a retained change has a change in the discarded half as well. -/
omit [Nonempty X] in
theorem other_half {D k : X × V d → Bool} (hd : Flat D) (hk : Aff k)
    {a x : X} {s t u : V d}
    (hs : D (a,s)) (ht : D (a,t)) (hu : D (x,u))
    (es : k (a,s) = false) (et : k (a,t) = true) (eu : k (x,u) = false) :
    ∃ v, k (x,v) && D (x,v) := by
  have id : tri (a,s) (a,t) (x,u) = (x,tri s t u) := by
    apply Prod.ext <;> simp
  refine ⟨tri s t u,?_⟩
  rw [← id,Bool.and_eq_true,hk,es,et,eu]
  exact ⟨rfl,hd.closed _ _ _ hs ht hu⟩

theorem integral_split {D k l : X × V d → Bool} (hd : Flat D) (hk : Aff k) (hl : Aff l) :
    ∃ P a b : X → Bool, Flat P ∧ Aff a ∧ Aff b ∧
      (∀ x, P x ↔ ∃ v, (!k (x,v)) && D (x,v)) ∧
      ∀ x, (∃ v, D (x,v)) →
        Integral (fun z => k z && D z) l x = if P x then a x else b x := by
  obtain ⟨P,hp,hpe,_⟩ := integrate (Flat.cut hk.flip hd)
  obtain ⟨Q,_,hqe,_,hL⟩ := integrate hd
  obtain ⟨b,hb,hb'⟩ := hL l hl
  have h0 (x : X) (hx : ∃ v, D (x,v)) (hn : ¬ P x) :
      Integral (fun z => k z && D z) l x = b x := by
    have e : ∀ v, (k (x,v) && D (x,v)) = D (x,v) := by
      intro v
      cases h : D (x,v)
      · simp
      · have : k (x,v) = true := by
          cases he : k (x,v)
          · exact False.elim (hn ((hpe x).mpr ⟨v,by simp [he,h]⟩))
          · rfl
        simp [this]
    rw [← hb' x ((hqe x).mpr hx)]
    simp [Integral,e]
  by_cases mix : ∃ y, P y ∧ ∃ t, k (y,t) && D (y,t)
  · obtain ⟨y,hy,t,ht⟩ := mix
    obtain ⟨s,hs⟩ := (hpe y).mp hy
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hs ht
    obtain ⟨R,_,hre,_,hI⟩ := integrate (Flat.cut hk hd)
    obtain ⟨a,ha,ha'⟩ := hI l hl
    refine ⟨P,a,b,hp,ha,hb,hpe,?_⟩
    intro x hx
    split
    next hf =>
      obtain ⟨u,hu⟩ := (hpe x).mp hf
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at hu
      exact ha' x ((hre x).mpr (other_half hd hk hs.2 ht.2 hu.2 hs.1 ht.1 hu.1))
    next hn => exact h0 x hx hn
  · refine ⟨P,_,b,hp,aConst false,hb,hpe,?_⟩
    intro x hx
    split
    next hf => exact integral_empty l x (fun h => mix ⟨x,hf,h⟩)
    next hn => exact h0 x hx hn

theorem leaf_answer {q : X → Nat → Bool} (hq : Flat (changes d q))
    {f : X → Nat} (hf : Leaf d f) :
    ∃ a : X → Bool, Aff a ∧ ∀ x, (∃ v, changes d q (x,v)) → variation q f x = a x := by
  obtain ⟨Q,_,hQ,⟨c,hc⟩,hI⟩ := integrate hq
  cases hf with
  | @endpoint d a ha =>
    refine ⟨_,ha.withConst c,?_⟩
    intro x hx
    have h := hc x ((hQ x).mpr hx)
    unfold changes at h
    dsimp only at h
    rw [edge_telescope] at h
    simp only [variation]
    cases a x
    · simp
    · simpa using h
  | half k =>
    obtain ⟨g,hg,he⟩ := hI _ (aSnd.atBit 0).flip
    refine ⟨g,hg,?_⟩
    intro x hx
    rw [← he x ((hQ x).mpr hx)]
    exact (half_edges k (q x)).symm

theorem public_exit {q : X → Nat → Bool} (hq : Flat (changes d q))
    {f r : X → Nat} {g : X → Bool} (hg : Aff g) (hf : Leaf d f)
    (hr : ∀ x, r x ≤ 2^d) (ht : Flag (variation q r)) :
    Flag (variation q (fun x => if g x then f x else r x)) := by
  obtain ⟨a,ha,he⟩ := leaf_answer hq hf
  obtain ⟨Q,hQ,hQ',_⟩ := integrate hq
  have ok := hQ.outside (aConst false) (Flag.branch hg ha ht)
  have eq : variation q (fun x => if g x then f x else r x) =
      fun x => if Q x then (if g x then a x else variation q r x) else false := by
    funext x
    by_cases h : Q x
    · rw [if_pos h]
      cases h0 : g x
      · simp [variation,h0]
      · simpa [variation,h0] using he x ((hQ' x).mp h)
    · rw [if_neg h]
      refine variation_empty x (fun hx => h ((hQ' x).mpr hx)) ?_
      split
      · exact hf.bound x
      · exact hr x
  rw [eq]; exact ok

theorem half_exit {q : X → Nat → Bool} (hq : Flat (changes (d+1) q))
    {o r : X → Nat} (s : Shift d o) (hr : ∀ x, r x ≤ 2^d)
    (ho : ∀ x, o x ≤ 2^d) (ht : Flag (variation (translateQ q o) r)) :
    Flag (variation q (fun x => o x + r x)) := by
  obtain ⟨Q,hQ,hQ',_⟩ := integrate hq
  obtain ⟨P,a,b,hp,ha,hb,hpe,he⟩ := integral_split hq s.hk s.hl
  have ok := hQ.outside (aConst false) (hp.outside hb (ht.add ha))
  have eq : variation q (fun x => o x + r x) =
      fun x => if Q x then (if P x then variation (translateQ q o) r x ^^ a x else b x)
                   else false := by
    funext x
    by_cases h : Q x
    · rw [if_pos h]
      have link : variation q (fun x => o x + r x) x =
          (variation (translateQ q o) r x ^^ variation q o x) := by
        simp only [variation,translateQ,Nat.add_zero]
        exact (by decide : ∀ a b c : Bool, (a ^^ c) = ((b ^^ c) ^^ (a ^^ b))) _ _ _
      rw [link,← s.prior q x,he x ((hQ' x).mp h)]
      split
      next => rfl
      next hn =>
        have empty : ¬ ∃ v, changes d (translateQ q o) (x,v) := by
          rintro ⟨v,hv⟩
          rw [change_eq s q] at hv
          exact hn ((hpe x).mpr ⟨s.m (x,v),by simp [s.inside]; exact hv⟩)
        rw [variation_empty x empty (hr x),Bool.false_xor]
    · rw [if_neg h]
      refine variation_empty x (fun hx => h ((hQ' x).mpr hx)) ?_
      have := hr x
      have := ho x
      rw [Nat.pow_succ]; omega
  rw [eq]
  exact ok

theorem varying {q : X → Nat → Bool} (hq : Flat (changes d q))
    {f : X → Nat} (hf : Form d f) : Flag (variation q f) := by
  induction hf generalizing q with
  | @stop d f hf =>
    obtain ⟨a,ha,he⟩ := leaf_answer hq hf
    obtain ⟨Q,hQ,hQ',_⟩ := integrate hq
    have ee : variation q f = fun x => if Q x then a x else false := by
      funext x; split
      next h => exact he x ((hQ' x).mp h)
      next h => exact variation_empty x (fun hx => h ((hQ' x).mpr hx)) (hf.bound x)
    rw [ee]; exact hQ.outside (aConst false) (.last ha)
  | test hg h hr ih => exact public_exit hq hg h hr.bound (ih hq)
  | takeHalf h hr ih =>
    obtain ⟨s⟩ := has_shift h
    exact half_exit hq s hr.bound h.bound (ih (translated_flat s hq))

theorem projection_general {q : X → Nat → Bool} (hq : Flat (changes d q))
    (ha : Aff (fun x => q x 0)) {f : X × V d → Bool} (hf : Flag f) :
    Flag (fun x => q x (count d f x)) := by
  have h := (varying hq (form_count hf)).add ha
  have cancel : ∀ a b : Bool, ((a ^^ b) ^^ a) = b := by decide
  simpa only [variation,cancel] using h

/-- Every affine decision list, with any number of private variables.
    The only hypothesis about the predicate is its affine change set. -/
theorem preserves (q : Nat → Bool)
    (h : Flat (fun v => edge q (val d v))) {f : X × V d → Bool} (hf : Flag f) :
    Flag (fun x => q (count d f x)) :=
  projection_general (q:=fun _ => q) (h.pre aSnd) (aConst _) hf

#print axioms AffineCount.projection_general
#print axioms AffineCount.preserves
end AffineCount
