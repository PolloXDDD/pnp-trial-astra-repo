/-
  Factorization of the constant vectors in the projection algorithm.
  The dynamic program below has one recursive call at each bit. The
  assignment enumeration on the other side is used only as a specification.
-/
import Projection
set_option autoImplicit false
namespace Certificate

variable {S A B : Type}
abbrev Assignment := Nat → Bool
structure Test (S : Type) where
  idx : Nat
  action : Bool → Action S

def prepend (b : Bool) (a : Assignment) : Assignment
  | 0 => b
  | j+1 => a j

def assignments : Nat → List Assignment
  | 0 => [fun _ => false]
  | m+1 => let ys := assignments m
           ys.map (prepend false) ++ ys.map (prepend true)

theorem assignments_len (m : Nat) : (assignments m).length = 2^m := by
  induction m with
  | zero => rfl
  | succ n ih => simp [assignments, ih, Nat.pow_succ, Nat.mul_two]

theorem total_append (xs ys : List A) (f : A → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

/-- In a private suffix a reset suppresses the contribution. -/
def actionOn (a : Action S) (o : Option S) : Option S :=
  match a with
  | .reset _ => none
  | .move f => o.map f

def reads : List (Test S) → Assignment → Option S → Option S
  | [], _, s => s
  | q :: qs, y, s => reads qs y (actionOn (q.action (y q.idx)) s)

@[simp] theorem reads_none (p : List (Test S)) (y : Assignment) :
    reads p y none = none := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    simp only [reads]
    cases h : q.action (y q.idx) <;> exact ih

/-- Delete queries at the head index. Decrement every surviving index. -/
def rest : List (Test S) → List (Test S)
  | [] => []
  | ⟨0,_⟩ :: qs => rest qs
  | ⟨j+1,a⟩ :: qs => ⟨j,a⟩ :: rest qs

/-- The contribution of the discarded queries at a single common bit value. -/
def front : List (Test S) → Bool → Option S → Option S
  | [], _, s => s
  | ⟨0,a⟩ :: qs, b, s => front qs b (actionOn (a b) s)
  | ⟨_+1,_⟩ :: qs, b, s => front qs b s

def Permutable (qs : List (Test S)) : Prop :=
  ∀ q ∈ qs, ∀ p ∈ qs, ∀ i j s,
    actionOn (q.action i) (actionOn (p.action j) s) =
    actionOn (p.action j) (actionOn (q.action i) s)

theorem perm_tail (t : Test S) (ts : List (Test S)) (h : Permutable (t::ts)) :
    Permutable ts :=
  fun q hq p hp => h q (List.mem_cons_of_mem _ hq) p (List.mem_cons_of_mem _ hp)

theorem rest_origin (q : Test S) (ts : List (Test S)) (h : q ∈ rest ts) :
    ∃ u ∈ ts, u.action = q.action := by
  induction ts with
  | nil => simp [rest] at h
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    cases i with
    | zero =>
      rw [rest] at h
      obtain ⟨p,hp,e⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, e⟩
    | succ i =>
      rw [rest] at h
      rcases List.mem_cons.mp h with rfl|hq
      · exact ⟨_,List.mem_cons.mpr (.inl rfl),rfl⟩
      · obtain ⟨p,hp,e⟩ := ih hq
        exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

theorem perm_rest (ts : List (Test S)) (h : Permutable ts) : Permutable (rest ts) := by
  intro q hq p hp i j s
  obtain ⟨a,ha,ea⟩ := rest_origin _ _ hq
  obtain ⟨b,hb,eb⟩ := rest_origin _ _ hp
  rw [← ea, ← eb]
  exact h a ha b hb i j s

theorem reads_commute (ts : List (Test S)) (a : Action S)
    (h : ∀ p ∈ ts, ∀ i o, actionOn a (actionOn (p.action i) o)
       = actionOn (p.action i) (actionOn a o)) (y : Assignment) (s : Option S) :
    reads ts y (actionOn a s) = actionOn a (reads ts y s) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [reads]
    rw [← h t (by simp) (y t.idx) s]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) _

theorem factor (ts : List (Test S)) (h : Permutable ts) (b : Bool)
    (y : Assignment) (s : Option S) :
    reads ts (prepend b y) s = front ts b (reads (rest ts) y s) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    have ht := perm_tail _ _ h
    obtain ⟨i,a⟩ := t
    cases i with
    | zero =>
      simp only [reads, prepend, front, rest]
      rw [ih ht, reads_commute (rest ts) (a b)]
      intro p hp j o
      obtain ⟨w,hw,he⟩ := rest_origin _ _ hp
      rw [← he]
      exact h _ (List.mem_cons.mpr (.inl rfl)) w (List.mem_cons_of_mem _ hw) b j o
    | succ i =>
      simp only [reads, prepend, rest, front]
      exact ih ht _

variable [DecidableEq S]
theorem hist_append (xs ys : List A) (s : A → Option S) :
    histogram (xs++ys) s = plus (histogram xs s) (histogram ys s) := by
  funext t
  exact total_append _ _ _

theorem hist_map (xs : List A) (f : A → B) (s : B → Option S) :
    histogram (xs.map f) s = histogram xs (fun a => s (f a)) := by
  funext t
  exact total_map _ _ _

def update (E : Enumeration S) (a : Action S) (v : Vec S) : Vec S :=
  match a with
  | .move f => route E f v
  | .reset _ => fun _ => 0

theorem update_hist (E : Enumeration S) (a : Action S) (ys : List A)
    (s : A → Option S) :
    update E a (histogram ys s) = histogram ys (fun y => actionOn a (s y)) := by
  cases a with
  | move f => exact route_histogram E f ys s
  | reset r =>
    funext t
    simp [update, histogram, actionOn, point]

def applyFront (E : Enumeration S) : List (Test S) → Bool → Vec S → Vec S
  | [], _, v => v
  | ⟨0,a⟩ :: qs, b, v => applyFront E qs b (update E (a b) v)
  | ⟨_+1,_⟩ :: qs, b, v => applyFront E qs b v

theorem front_hist (E : Enumeration S) (ts : List (Test S)) (b : Bool)
    (ys : List A) (s : A → Option S) :
    applyFront E ts b (histogram ys s) = histogram ys (fun y => front ts b (s y)) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,a⟩ := t
    cases i with
    | zero =>
      rw [applyFront, update_hist, ih]
      rfl
    | succ i => exact ih s

/-- Evaluate by grouping all occurrences of a single bit at a time.
    The cost bound assumes that intermediate vectors are tabulated. -/
def groupCount (E : Enumeration S) : Nat → List (Test S) → Option S → Vec S
  | 0, ts, s => point (reads ts (fun _ => false) s)
  | m+1, ts, s =>
    let v := groupCount E m (rest ts) s
    plus (applyFront E ts false v) (applyFront E ts true v)

theorem grouped_count (E : Enumeration S) (m : Nat) (ts : List (Test S))
    (h : Permutable ts) (s : Option S) :
    groupCount E m ts s = histogram (assignments m) (fun y => reads ts y s) := by
  induction m generalizing ts with
  | zero =>
    funext t
    simp [groupCount, histogram, assignments, total]
  | succ m ih =>
    rw [groupCount, ih _ (perm_rest ts h)]
    simp only [assignments, hist_append, hist_map, front_hist, factor ts h]

/-- Realize a list of private tests as layers. -/
def layers (ts : List (Test S)) : Program S Assignment :=
  ts.map (fun t => Layer.bit (fun y => t.action (y t.idx)))

omit [DecidableEq S] in
theorem reads_future (ts : List (Test S)) (y : Assignment) (s : S) :
    reads ts y (some s) = future (layers ts) y s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [reads, layers, List.map_cons, future]
    cases e : t.action (y t.idx) with
    | reset r => simp [actionOn]
    | move f => exact ih _

theorem group_forecast (E : Enumeration S) (m : Nat) (ts : List (Test S))
    (h : Permutable ts) (s : S) :
    groupCount E m ts (some s) =
    forecast (assignments m) (layers ts) (fun _ => s) := by
  rw [grouped_count E m ts h]
  simp only [forecast, reads_future]

/-- Keep precisely those assignments whose bit i equals b. -/
def gate (i : Nat) (b : Bool) (s : S) : Test S :=
  ⟨i,fun a => if b = a then .move id else .reset s⟩

omit [DecidableEq S] in
theorem gated (ts : List (Test S)) (h : Permutable ts) (i : Nat) (b : Bool)
    (s : S) : Permutable (gate i b s :: ts) := by
  intro p hp q hq v w o
  rcases List.mem_cons.mp hp with rfl|hp
  · simp only [gate]
    by_cases hv : b = v
    · simp [hv, actionOn]
    · simp [hv, actionOn]
      cases e : q.action w <;> rfl
  · rcases List.mem_cons.mp hq with rfl|hq
    · simp only [gate]
      by_cases hw : b = w
      · simp [hw, actionOn]
      · simp [hw, actionOn]
        cases e : p.action v <;> rfl
    · exact h p hp q hq v w o

def contribution (E : Enumeration S) (m : Nat) (ts : List (Test S))
    (q : Test S) (b : Bool) : Vec S :=
  match q.action b with
  | .move _ => fun _ => 0
  | .reset s => groupCount E m (gate q.idx b s :: ts) (some s)

theorem contribution_eq (E : Enumeration S) (m : Nat) (ts : List (Test S))
    (h : Permutable ts) (q : Test S) (b : Bool) :
    contribution E m ts q b =
    histogram (assignments m) (fun y =>
      if b = y q.idx then
         match q.action b with
         | .reset s => future (layers ts) y s
         | .move _ => none
      else none) := by
  unfold contribution
  cases he : q.action b with
  | move f => funext t; simp [histogram, point]
  | reset s =>
    simp only
    rw [grouped_count E m _ (gated ts h _ _ _)]
    apply congrArg (histogram (assignments m))
    funext y
    by_cases hv : b = y q.idx
    · simp [reads, gate, hv, actionOn, reads_future]
    · simp [reads, gate, hv, actionOn]

theorem group_incoming (E : Enumeration S) (m : Nat) (ts : List (Test S))
    (h : Permutable ts) (q : Test S) :
    plus (contribution E m ts q false) (contribution E m ts q true) =
      incoming (assignments m) (layers ts) (fun y => q.action (y q.idx)) := by
  rw [contribution_eq E m ts h, contribution_eq E m ts h]
  funext t
  unfold plus incoming histogram
  rw [← total_add]
  apply congrArg (total (assignments m))
  funext y
  cases he : y q.idx <;> cases h₀ : q.action false <;> cases h₁ : q.action true <;>
    simp [point, he, h₀, h₁]

#print axioms Certificate.grouped_count
#print axioms Certificate.group_forecast
#print axioms Certificate.group_incoming
end Certificate
