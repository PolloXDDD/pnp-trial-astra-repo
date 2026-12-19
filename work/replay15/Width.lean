/-
  A finite code for capped vectors of prescribed total.
  Imports the count invariant from Projection.lean.
-/
import Projection
set_option autoImplicit false
namespace Certificate
variable {S Y : Type}

/-- All words obtained by prefixing a symbol from 0 to q-1. -/
def extend (q : Nat) (xs : List (List Nat)) : List (List Nat) :=
  (List.range q).flatMap (fun a => xs.map (fun v => a :: v))

def words (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => extend q (words q d)

/-- A list of slots covering all saturated vectors, with the first
    saturated position determining the recursion. -/
def slots (c : Nat) : Nat → List (List Nat)
  | 0 => []
  | d+1 => (words (c+1) d).map (fun v => c :: v) ++ extend c (slots c d)

theorem extend_len (q : Nat) (xs : List (List Nat)) :
    (extend q xs).length = q * xs.length := by
  suffices ∀ a : List Nat,
      (a.flatMap (fun j => xs.map (fun v => j :: v))).length = a.length * xs.length by
    simpa [extend] using this (List.range q)
  intro a
  induction a with
  | nil => simp
  | cons i a ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem words_len (q d : Nat) : (words q d).length = q^d := by
  induction d with
  | zero => simp [words]
  | succ d ih => simp only [words, extend_len, ih, Nat.pow_succ, Nat.mul_comm]

theorem slots_count (c d : Nat) :
    (slots c d).length + c^d = (c+1)^d := by
  induction d with
  | zero => simp [slots]
  | succ d ih =>
    simp only [slots, List.length_append, List.length_map, words_len, extend_len,
      Nat.pow_succ]
    have h := congrArg (fun a => c * a) ih
    simp only [Nat.mul_add] at h
    rw [Nat.mul_comm (c^d), Nat.add_assoc, h, Nat.mul_comm ((c+1)^d), Nat.add_mul, Nat.one_mul]
    omega

theorem slots_len (c d : Nat) :
    (slots c d).length = (c+1)^d - c^d := by
  have h := slots_count c d
  omega

theorem mem_extend (a q : Nat) (v : List Nat) (xs : List (List Nat))
    (ha : a < q) (hv : v ∈ xs) : a :: v ∈ extend q xs := by
  exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

theorem mem_words (q : Nat) (v : List Nat) (h : ∀ a ∈ v, a < q) :
    v ∈ words q v.length := by
  induction v with
  | nil => simp [words]
  | cons a v ih =>
    rw [List.length_cons, words]
    exact mem_extend _ _ _ _ (h a (by simp)) (ih (fun t ht => h t (by simp [ht])))

theorem mem_slots (c : Nat) (v : List Nat) (h : ∀ a ∈ v, a ≤ c) (hs : c ∈ v) :
    v ∈ slots c v.length := by
  induction v with
  | nil => simp at hs
  | cons a v ih =>
    rw [List.length_cons, slots]
    by_cases hca : a = c
    · subst a
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨v, mem_words _ _ (fun t ht => Nat.lt_succ_of_le (h t (by simp [ht]))), rfl⟩
    · have hac := h a (by simp)
      apply List.mem_append_right
      apply mem_extend _ _ _ _ (by omega)
      apply ih (fun t ht => h t (by simp [ht]))
      exact (List.mem_cons.mp hs).resolve_left (Ne.symm hca)

def trim (c : Nat) (v : List Nat) := v.map (fun t => min c t)

/-- Unsaturated vectors are sent to impossible saturated vectors. -/
def encode (c : Nat) (v : List Nat) : List Nat :=
  match v with
  | [] => []
  | a :: w => if c ∈ a :: w then a :: w else c :: w

def decode (T : Nat) (v : List Nat) : List Nat :=
  match v with
  | [] => []
  | a :: w => if T < a + w.sum then (T - w.sum) :: w else a :: w

theorem trim_sum (c : Nat) (v : List Nat) : (trim c v).sum ≤ v.sum := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    change min c a + (trim c w).sum ≤ a + w.sum
    omega

theorem unchanged (c : Nat) (v : List Nat) (h : c ∉ trim c v) :
    trim c v = v := by
  induction v with
  | nil => rfl
  | cons a w ih =>
    change c ∉ min c a :: trim c w at h
    have ha : c ≠ min c a := fun e => h (List.mem_cons.mpr (.inl e))
    have hw : c ∉ trim c w := fun e => h (List.mem_cons.mpr (.inr e))
    change min c a :: trim c w = a :: w
    rw [ih hw, Nat.min_eq_right (by omega : a ≤ c)]

theorem decode_encode (c : Nat) (v : List Nat) :
    decode v.sum (encode c (trim c v)) = trim c v := by
  cases v with
  | nil => rfl
  | cons a w =>
    by_cases h : c ∈ trim c (a :: w)
    · change c ∈ min c a :: trim c w at h
      change decode (a+w.sum) (encode c (min c a :: trim c w)) = _
      have ht := trim_sum c w
      rw [encode, if_pos h, decode, if_neg (by omega)]
      rfl
    · have he := unchanged c _ h
      rw [he]
      rw [he] at h
      have ha : a < c := by
        change c ∉ a :: w at h
        change min c a :: trim c w = a :: w at he
        have h1 := (List.cons.inj he).1
        have h2 : c ≠ a := fun e => h (List.mem_cons.mpr (.inl e))
        omega
      rw [encode, if_neg h, decode, List.sum_cons, if_pos (by omega),
          Nat.add_sub_cancel]

theorem slot_exists (c : Nat) (v : List Nat) (hne : v ≠ []) :
    encode c (trim c v) ∈ slots c v.length := by
  cases v with
  | nil => contradiction
  | cons a w =>
    have hw : ∀ t ∈ trim c w, t ≤ c := by
      intro t ht
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
      exact Nat.min_le_left _ _
    have hb : ∀ i, i ≤ c → c ∈ i :: trim c w →
        i :: trim c w ∈ slots c (a :: w).length := by
      intro i hi hs
      have hm := mem_slots c (i :: trim c w) (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|h
        · exact hi
        · exact hw _ h) hs
      simpa only [trim, List.length_cons, List.length_map] using hm
    change encode c (min c a :: trim c w) ∈ _
    rw [encode]
    split
    · exact hb _ (Nat.min_le_left _ _) (by assumption)
    · exact hb _ (Nat.le_refl _) (by simp)

/-- The number of assignments included by the suffix is pointwise
    independent of the current state and of all public transformations. -/
def live (p : Program S Y) (y : Y) : Nat :=
  match p with
  | [] => 1
  | .pub _ :: q => live q y
  | .bit a :: q =>
    match a y with
    | .reset _ => 0
    | .move _ => live q y

variable [DecidableEq S]
theorem unit_mass (E : Enumeration S) (p : Program S Y) (y : Y) (s : S) :
    total E.all (point (future p y s)) = live p y := by
  induction p generalizing s with
  | nil =>
    have he : point (some s) = fun t => if s = t then 1 else 0 := by
      funext t; simp [point]
    rw [future, he, E.once, live]
  | cons x q ih =>
    cases x with
    | pub a => exact ih s
    | bit a =>
      simp only [future, live]
      cases h : a y with
      | reset _ =>
        have he : point (S := S) none = fun _ => 0 := by funext t; simp [point]
        simp [he]
      | move f => exact ih (f s)

theorem known_mass (E : Enumeration S) (p : Program S Y) (ys : List Y) (s : Y → S) :
    total E.all (forecast ys p s) = total ys (live p) := by
  induction ys with
  | nil => exact total_zero E.all
  | cons y ys ih =>
    change total E.all (fun t => point (future p y (s y)) t + forecast ys p s t) = _
    rw [total_add, unit_mass, ih]
    rfl

omit [DecidableEq S] in
theorem total_list (xs : List S) (v : S → Nat) :
    (xs.map v).sum = total xs v := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]

/-- The slot list has exactly (c+1)^d - c^d entries.  Decoding any
    reachable capped histogram requires only the prescribed mass. -/
theorem width_certificate (c : Nat) (E : Enumeration S) (hne : E.all ≠ [])
    (p : Program S Y) (ys : List Y) (s : Y → S) :
    (slots c E.all.length).length = (c+1)^E.all.length - c^E.all.length ∧
    ∃ v ∈ slots c E.all.length, decode (total ys (live p)) v =
      E.all.map (cap c (forecast ys p s)) := by
  refine ⟨slots_len _ _, ?_⟩
  let a := E.all.map (forecast ys p s)
  have ha : a.length = E.all.length := by simp [a]
  have hn : a ≠ [] := by simpa [a] using hne
  have m : a.sum = total ys (live p) := (total_list _ _).trans (known_mass E p ys s)
  have hslot := slot_exists c a hn
  rw [ha] at hslot
  refine ⟨_, hslot, ?_⟩
  rw [← m, decode_encode]
  simp [trim, a, List.map_map, Function.comp_def, cap]

theorem binary_bound (c : Nat) : (slots c 2).length = 2*c+1 := by
  rw [slots_len, Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

#print axioms Certificate.width_certificate
#print axioms Certificate.binary_bound
end Certificate
