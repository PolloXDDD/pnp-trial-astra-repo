/-
  Restricted certificate access: the projection invariant.
  Lean 4.19.0 with Std alone. Each entry in the list of assignments has
  unit weight. Repetitions therefore also allow integral multiplicities.
-/
import Std
set_option autoImplicit false

namespace Certificate
variable {S Y A B : Type}

def total (xs : List A) (f : A → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: ys => f x + total ys f

@[simp] theorem total_zero (xs : List A) :
    total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]

theorem total_add (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]; omega

theorem total_map (xs : List A) (f : A → B) (g : B → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]

def states : (d : Nat) → List (Fin d)
  | 0 => []
  | n+1 => (0 : Fin (n+1)) :: (states n).map Fin.succ

@[simp] theorem states_size (d : Nat) : (states d).length = d := by
  induction d with
  | zero => rfl
  | succ n ih => simp [states, ih]

structure Enumeration (S : Type) [DecidableEq S] where
  all : List S
  once : ∀ s : S, total all (fun t => if s = t then 1 else 0) = 1

def finEnum (d : Nat) : Enumeration (Fin d) where
  all := states d
  once := by
    induction d with
    | zero => intro s; exact Fin.elim0 s
    | succ d ih =>
      intro s
      refine Fin.cases ?_ (fun t => ?_) s
      · have ne : ∀ i : Fin d, (0 : Fin (d+1)) ≠ i.succ := fun i => Ne.symm i.succ_ne_zero
        simp [states, total, total_map, ne]
      · simp [states, total, total_map, Fin.succ_ne_zero, ih]

abbrev Vec (S : Type) := S → Nat

def plus (u v : Vec S) : Vec S := fun z => u z + v z

def cap (c : Nat) (u : Vec S) : Vec S := fun z => min c (u z)

variable [DecidableEq S]

def point (o : Option S) : Vec S :=
  fun t => if o = some t then 1 else 0

def histogram (ys : List Y) (a : Y → Option S) : Vec S :=
  fun t => total ys (fun y => point (a y) t)

def route (E : Enumeration S) (f : S → S) (v : Vec S) : Vec S :=
  fun t => total E.all (fun s => if f s = t then v s else 0)

@[simp] theorem histogram_cons (y : Y) (ys : List Y) (a : Y → Option S) :
    histogram (y :: ys) a = plus (point (a y)) (histogram ys a) := rfl

theorem route_add (E : Enumeration S) (f : S → S) (u v : Vec S) :
    route E f (plus u v) = plus (route E f u) (route E f v) := by
  funext t
  unfold route plus
  rw [← total_add]
  apply congrArg (total E.all)
  funext s
  split <;> simp

theorem route_point (E : Enumeration S) (f : S → S) (o : Option S) :
    route E f (point o) = point (o.map f) := by
  funext t
  cases o with
  | none => simp [route, point]
  | some a =>
    simp only [route, point, Option.map_some', Option.some.injEq]
    by_cases he : f a = t
    · rw [if_pos he]
      refine Eq.trans ?_ (E.once a)
      apply congrArg (total E.all)
      funext s
      by_cases h : a = s
      · subst s; simp [he]
      · simp [h]
    · rw [if_neg he]
      refine Eq.trans ?_ (total_zero E.all)
      apply congrArg (total E.all)
      funext s
      by_cases h : a = s
      · subst s; simp [he]
      · simp [h]

theorem route_histogram (E : Enumeration S) (f : S → S) (ys : List Y)
    (a : Y → Option S) :
    route E f (histogram ys a) = histogram ys (fun y => (a y).map f) := by
  induction ys with
  | nil => funext t; simp [histogram, route, total]
  | cons y ys ih => rw [histogram_cons, route_add, route_point, ih, histogram_cons]

omit [DecidableEq S] in
theorem cap_add (c : Nat) (u v : Vec S) :
    cap c (plus (cap c u) (cap c v)) = cap c (plus u v) := by
  funext t
  simp only [cap, plus]
  omega

theorem cap_total (c : Nat) (xs : List A) (f : A → Nat) :
    min c (total xs (fun a => min c (f a))) = min c (total xs f) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [total]
    omega

theorem cap_route (c : Nat) (E : Enumeration S) (f : S → S) (v : Vec S) :
    cap c (route E f (cap c v)) = cap c (route E f v) := by
  funext t
  simp only [cap, route]
  rw [← cap_total c E.all (fun s => if f s = t then v s else 0)]
  apply congrArg (min c)
  apply congrArg (total E.all)
  funext s
  split <;> simp

inductive Action (S : Type) where
  | move : (S → S) → Action S
  | reset : S → Action S

def Action.eval (a : Action S) (s : S) : S :=
  match a with
  | .move f => f s
  | .reset t => t

inductive Layer (S Y : Type) where
  | pub : Action S → Layer S Y
  | bit : (Y → Action S) → Layer S Y

abbrev Program (S Y : Type) := List (Layer S Y)

def run (p : Program S Y) (y : Y) (s : S) : S :=
  match p with
  | [] => s
  | .pub a :: q => run q y (a.eval s)
  | .bit a :: q => run q y ((a y).eval s)

/-- Public layers are skipped. Any later private reset suppresses the contribution. -/
def future (p : Program S Y) (y : Y) (s : S) : Option S :=
  match p with
  | [] => some s
  | .pub _ :: q => future q y s
  | .bit a :: q =>
    match a y with
    | .reset _ => none
    | .move f => future q y (f s)

def Past (f : S → S) (p : Program S Y) : Prop :=
  ∀ (a : Y → Action S), Layer.bit a ∈ p →
    ∀ y g, a y = .move g → ∀ s, g (f s) = f (g s)

def Compatible : Program S Y → Prop
  | [] => True
  | .pub (.move f) :: q => Past f q ∧ Compatible q
  | .pub (.reset _) :: q => Compatible q
  | .bit _ :: q => Compatible q

omit [DecidableEq S] in
theorem future_commutes (f : S → S) (p : Program S Y) (h : Past f p)
    (y : Y) (s : S) :
    (future p y s).map f = future p y (f s) := by
  induction p generalizing s with
  | nil => rfl
  | cons x q ih =>
    have ht : Past f q := fun a ha => h a (List.mem_cons_of_mem _ ha)
    cases x with
    | pub a => exact ih ht s
    | bit a =>
      simp only [future]
      cases e : a y with
      | reset t => rfl
      | move g =>
        simp only [h a (by simp) y g e s]
        exact ih ht (g s)

def forecast (ys : List Y) (p : Program S Y) (a : Y → S) : Vec S :=
  histogram ys (fun y => future p y (a y))

def incoming (ys : List Y) (p : Program S Y) (a : Y → Action S) : Vec S :=
  histogram ys (fun y => match a y with
    | .move _ => none
    | .reset t => future p y t)

theorem public_step (E : Enumeration S) (ys : List Y) (p : Program S Y)
    (a : Y → S) (f : S → S) (h : Past f p) :
    route E f (forecast ys p a) = forecast ys p (fun y => f (a y)) := by
  unfold forecast
  rw [route_histogram]
  simp only [future_commutes f p h]

theorem private_step (ys : List Y) (p : Program S Y) (s : Y → S)
    (a : Y → Action S) :
    plus (forecast ys (.bit a :: p) s) (incoming ys p a) =
      forecast ys p (fun y => (a y).eval (s y)) := by
  funext t
  unfold plus forecast incoming histogram
  rw [← total_add]
  apply congrArg (total ys)
  funext y
  simp only [future]
  cases e : a y <;> simp [Action.eval, point]

/-- One capped count vector is streamed forward. Public bit choices have already
    been specialized, but the private precomputations ignore all public layers. -/
def simulate (c : Nat) (E : Enumeration S) (ys : List Y)
    (p : Program S Y) (v : Vec S) : Vec S :=
  match p with
  | [] => v
  | .pub (.move f) :: q => simulate c E ys q (cap c (route E f v))
  | .pub (.reset s) :: q =>
      simulate c E ys q (cap c (forecast ys q (fun _ => s)))
  | .bit a :: q =>
      simulate c E ys q (cap c (plus v (cap c (incoming ys q a))))

theorem invariant (c : Nat) (E : Enumeration S) (ys : List Y)
    (p : Program S Y) (h : Compatible p) (s : Y → S) :
    simulate c E ys p (cap c (forecast ys p s)) =
    cap c (histogram ys (fun y => some (run p y (s y)))) := by
  induction p generalizing s with
  | nil => rfl
  | cons x q ih =>
    cases x with
    | pub a =>
      cases a with
      | move f =>
        change Past f q ∧ Compatible q at h
        change simulate c E ys q (cap c (route E f (cap c (forecast ys q s)))) = _
        rw [cap_route, public_step E ys q s f h.1]
        exact ih h.2 (fun y => f (s y))
      | reset t => exact ih h (fun _ => t)
    | bit a =>
      simp only [simulate, cap_add, private_step]
      exact ih h (fun y => (a y).eval (s y))

def accept (E : Enumeration S) (F : S → Bool) (v : Vec S) : Nat :=
  total E.all (fun s => if F s then v s else 0)

theorem accept_histogram (E : Enumeration S) (F : S → Bool) (ys : List Y)
    (r : Y → S) :
    accept E F (histogram ys (fun y => some (r y))) =
      total ys (fun y => if F (r y) then 1 else 0) := by
  induction ys with
  | nil => simp [histogram, accept, total]
  | cons y ys ih =>
    rw [histogram_cons]
    have ha : ∀ u v, accept E F (plus u v) = accept E F u + accept E F v := by
      intro u v
      unfold accept plus
      rw [← total_add]
      apply congrArg (total E.all)
      funext s
      split <;> simp
    rw [ha, ih, total]
    apply congrArg (· + _)
    simp only [accept, point, Option.some.injEq]
    by_cases hy : F (r y) = true
    · rw [if_pos hy]
      refine Eq.trans ?_ (E.once (r y))
      apply congrArg (total E.all)
      funext s
      by_cases hs : r y = s
      · subst s; simp [hy]
      · simp [hs]
    · rw [if_neg hy]
      refine Eq.trans ?_ (total_zero E.all)
      apply congrArg (total E.all)
      funext s
      by_cases hs : r y = s
      · subst s; simp [hy]
      · simp [hs]

theorem projection (c : Nat) (E : Enumeration S) (ys : List Y)
    (p : Program S Y) (h : Compatible p) (s : S) (F : S → Bool) :
    min c (accept E F (simulate c E ys p (cap c (forecast ys p (fun _ => s))))) =
    min c (total ys (fun y => if F (run p y s) then 1 else 0)) := by
  rw [invariant c E ys p h, ← accept_histogram E F ys (fun y => run p y s)]
  unfold accept cap
  rw [← cap_total c E.all (fun a => if F a then histogram ys
      (fun y => some (run p y s)) a else 0)]
  apply congrArg (min c)
  apply congrArg (total E.all)
  funext a
  split <;> simp

#print axioms Certificate.projection
end Certificate
