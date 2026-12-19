/-
  Coverage of all m-bit words and the width certificate at any cut.
  This file is a further check on the indexing and quantifiers.
-/
import Bridge
set_option autoImplicit false
namespace Certificate
variable {X Y S : Type}

theorem words_exact (m : Nat) (y : Assignment) :
    y ∈ assignments m ↔ ∀ j, m ≤ j → y j = false := by
  induction m generalizing y with
  | zero =>
    simp only [assignments, List.mem_singleton]
    constructor
    · intro e; subst y; intros; rfl
    · intro h; funext j; exact h j (Nat.zero_le j)
  | succ m ih =>
    simp only [assignments, List.mem_append, List.mem_map]
    constructor
    · intro h j hj
      cases j with
      | zero => omega
      | succ j =>
        rcases h with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
        · exact (ih a).mp ha j (by omega)
        · exact (ih a).mp ha j (by omega)
    · intro h
      let tail : Assignment := fun i => y (i+1)
      have ht : tail ∈ assignments m := (ih tail).mpr
        (fun j hj => h (j+1) (by omega))
      cases he : y 0
      · left; refine ⟨tail,ht,?_⟩
        funext i; cases i with
        | zero => exact he.symm
        | succ => rfl
      · right; refine ⟨tail,ht,?_⟩
        funext i; cases i with
        | zero => exact he.symm
        | succ => rfl

theorem words_nodup (m : Nat) : (assignments m).Nodup := by
  induction m with
  | zero => exact List.pairwise_singleton _ _
  | succ m ih =>
    have h : ∀ b : Bool, ((assignments m).map (prepend b)).Nodup := by
      intro b
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp (l := assignments m) ?_ ih
      intro x y ne he
      apply ne
      funext j
      exact congrFun he (j+1)
    apply List.pairwise_append.mpr
    refine ⟨h false, h true, ?_⟩
    intro a ha b hb he
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    have hn : false = true := congrFun he 0
    contradiction

variable [DecidableEq S]

/-- Stop the simulation after the indicated prefix, using the private
    queries in the rest of the program when preparing its constants. -/
def runToCut (c : Nat) (E : Enumeration S) (ys : List Y) (suffix : Program S Y)
    (p : Program S Y) (v : Vec S) : Vec S :=
  match p with
  | [] => v
  | .pub (.move f) :: q => runToCut c E ys suffix q (cap c (route E f v))
  | .pub (.reset s) :: q => runToCut c E ys suffix q
      (cap c (forecast ys (q ++ suffix) (fun _ => s)))
  | .bit a :: q => runToCut c E ys suffix q
      (cap c (plus v (cap c (incoming ys (q ++ suffix) a))))

theorem cut_composition (c : Nat) (E : Enumeration S) (ys : List Y)
    (p q : Program S Y) (v : Vec S) :
    simulate c E ys (p ++ q) v =
    simulate c E ys q (runToCut c E ys q p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | pub f => cases f <;> exact ih _
    | bit b => exact ih _

theorem state_at_cut (c : Nat) (E : Enumeration S) (ys : List Y)
    (p q : Program S Y) (h : Compatible (p++q)) (s : Y → S) :
    runToCut c E ys q p (cap c (forecast ys (p++q) s)) =
    cap c (forecast ys q (fun y => run p y (s y))) := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | pub f =>
      cases f with
      | move g =>
        change Past g (p++q) ∧ Compatible (p++q) at h
        change runToCut c E ys q p
          (cap c (route E g (cap c (forecast ys (p++q) s)))) = _
        rw [cap_route, public_step E ys (p++q) s g h.1]
        exact ih h.2 (fun y => g (s y))
      | reset t => exact ih h (fun _ => t)
    | bit b =>
      simp only [runToCut, List.cons_append, cap_add, private_step]
      exact ih h (fun y => (b y).eval (s y))

omit [DecidableEq S] in
theorem specialize_append (p q : Schedule S X) (x : X) :
    specialize (p++q) x = specialize p x ++ specialize q x := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [specialize, ih]

omit [DecidableEq S] in
theorem binary_append (p q : List (Binary X)) :
    binaryProgram (p++q) = binaryProgram p ++ binaryProgram q := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [binaryProgram, ih]

/-- For each given cut the same decoder and the same list of 2*c+1
    slots work simultaneously for EVERY public input and start state. -/
theorem width_two_every_cut (p q : List (Binary X)) (c m : Nat) :
    (slots c 2).length = 2*c+1 ∧
    ∃ T : Nat, ∀ (x : X) (s : Bool), ∃ code ∈ slots c 2,
      let first := specialize (binaryProgram p) x
      let last := specialize (binaryProgram q) x
      let ys := assignments m
      let init := cap c (forecast ys (first++last) (fun _ => s))
      decode T code = binEnum.all.map (runToCut c binEnum ys last first init) := by
  have hne : binEnum.all ≠ [] := by simp [binEnum]
  refine ⟨binary_bound c, total (assignments m)
     (live (layers (tests (binaryProgram q)))), ?_⟩
  intro x s
  have h := bin_compatible (p++q) x
  rw [binary_append, specialize_append] at h
  let cur := fun y => run (specialize (binaryProgram p) x) y s
  obtain ⟨a,ha,he⟩ := suffix_slots c m binEnum hne (binaryProgram q) x cur
  refine ⟨a, ha, ?_⟩
  dsimp only
  rw [state_at_cut _ _ _ _ _ h]
  exact he

#print axioms Certificate.words_exact
#print axioms Certificate.words_nodup
#print axioms Certificate.cut_composition
#print axioms Certificate.width_two_every_cut
end Certificate
