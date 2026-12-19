/-
  Boolean affine spaces, decision lists, and systems of affine equations.
  A map is affine if it preserves a+b+c. Only the identities actually
  needed for the ambient spaces are assumed. All instances on cubes are
  explicit. No mathlib dependency.
-/
import Std
set_option autoImplicit false
namespace AffineCount

class Space (X : Type) where
  tri : X → X → X → X
  left : ∀ x y, tri x x y = y
  right : ∀ x y, tri x y y = x
  diag : ∀ x y, tri x y x = y

export Space (tri)
attribute [simp] Space.left Space.right Space.diag

instance : Space Bool where
  tri a b c := (a ^^ b) ^^ c
  left := by decide
  right := by decide
  diag := by decide

instance : Space Unit where
  tri _ _ _ := ()
  left := by intros; rfl
  right := by intros; rfl
  diag := by intros; rfl

variable {X Y Z : Type} [Space X] [Space Y] [Space Z]

instance : Space (X × Y) where
  tri a b c := (tri a.1 b.1 c.1, tri a.2 b.2 c.2)
  left := by intros; simp
  right := by intros; simp
  diag := by intros; simp

instance {I : Type} : Space (I → Bool) where
  tri a b c i := tri (a i) (b i) (c i)
  left := by intros; funext; simp
  right := by intros; funext; simp
  diag := by intros; funext; simp

theorem tri_bool (a b c : Bool) : tri a b c = ((a ^^ b) ^^ c) := rfl
@[simp] theorem tri_fst (a b c : X × Y) : (tri a b c).1 = tri a.1 b.1 c.1 := rfl
@[simp] theorem tri_snd (a b c : X × Y) : (tri a b c).2 = tri a.2 b.2 c.2 := rfl
@[simp] theorem tri_func {I : Type} (a b c : I → Bool) (i : I) :
    tri a b c i = tri (a i) (b i) (c i) := rfl

def Aff (f : X → Y) : Prop := ∀ x y z, f (tri x y z) = tri (f x) (f y) (f z)

theorem aId : Aff (fun x : X => x) := by intros x y z; rfl
theorem aConst (y : Y) : Aff (fun _ : X => y) := by intro x x' x''; simp
theorem aFst : Aff (@Prod.fst X Y) := by intro x y z; rfl
theorem aSnd : Aff (@Prod.snd X Y) := by intro x y z; rfl

theorem Aff.pair {f : X → Y} {g : X → Z} (hf : Aff f) (hg : Aff g) :
    Aff (fun x => (f x,g x)) := by
  intro x y z
  dsimp only
  rw [hf,hg]
  rfl

theorem Aff.pre {f : X → Y} {g : Y → Z} (hg : Aff g) (hf : Aff f) :
    Aff (fun x => g (f x)) := by
  intro x y z
  dsimp only
  rw [hf,hg]

theorem Aff.flip {f : X → Bool} (hf : Aff f) : Aff (fun x => ! f x) := by
  intro x y z
  dsimp only
  rw [hf]
  have ht : ∀ a b c : Bool, (!tri a b c) = tri (!a) (!b) (!c) := by decide
  apply ht

theorem Aff.add {f g : X → Bool} (hf : Aff f) (hg : Aff g) :
    Aff (fun x => f x ^^ g x) := by
  intro x y z
  dsimp only
  rw [hf,hg]
  have ht : ∀ a b c d e h : Bool,
      (tri a b c ^^ tri d e h) = tri (a ^^ d) (b ^^ e) (c ^^ h) := by decide
  apply ht

theorem Aff.withConst {f : X → Bool} (hf : Aff f) (v : Bool) :
    Aff (fun x => f x && v) := by
  cases v <;> simp
  · exact aConst _
  · exact hf

/-- A derivative of a joint affine bit in a private direction
    is the same at every public argument. -/
theorem Aff.diff {g : X × Y → Bool} (hg : Aff g) (a b : X) (s t : Y) :
    (g (a,s) ^^ g (a,t)) = (g (b,s) ^^ g (b,t)) := by
  have e := hg (a,s) (b,s) (b,t)
  have eq : tri (a,s) (b,s) (b,t) = (a,t) := by
    apply Prod.ext <;> simp
  rw [eq, tri_bool] at e
  rw [e]
  exact (by decide : ∀ x y z : Bool, (x ^^ (x ^^ y ^^ z)) = (y ^^ z)) _ _ _

inductive Flag : (X → Bool) → Prop
  | last {a} (ha : Aff a) : Flag a
  | branch {g a f : X → Bool} (hg : Aff g) (ha : Aff a) (tail : Flag f) :
      Flag (fun x => if g x then a x else f x)

theorem Flag.pre {g : Y → Bool} (h : Flag g) {u : X → Y} (hu : Aff u) :
    Flag (fun x => g (u x)) := by
  induction h with
  | last ha => exact .last (ha.pre hu)
  | branch hg ha _ ih => exact .branch (hg.pre hu) (ha.pre hu) ih

theorem Flag.add {f g : X → Bool} (h : Flag f) (hg : Aff g) :
    Flag (fun x => f x ^^ g x) := by
  induction h with
  | last ha => exact .last (ha.add hg)
  | @branch p a f hp ha _ ih =>
    have e : (fun x => (if p x then a x else f x) ^^ g x) =
        fun x => if p x then a x ^^ g x else f x ^^ g x := by
      funext x; split <;> rfl
    rw [e]
    exact .branch hp (ha.add hg) ih

inductive Flat : (X → Bool) → Prop
  | full : Flat (fun _ => true)
  | cut {g D} (hg : Aff g) (hd : Flat D) : Flat (fun x => g x && D x)

theorem Flat.one {g : X → Bool} (hg : Aff g) : Flat g := by
  simpa using Flat.cut hg Flat.full

theorem Flat.pre {D : Y → Bool} (h : Flat D) {u : X → Y} (hu : Aff u) :
    Flat (fun x => D (u x)) := by
  induction h with
  | full => exact .full
  | cut ha _ ih => exact .cut (ha.pre hu) ih

theorem Flat.join {D E : X → Bool} (hd : Flat D) (he : Flat E) :
    Flat (fun x => D x && E x) := by
  induction hd with
  | full => simpa using he
  | cut hg _ ih => simpa [Bool.and_assoc] using Flat.cut hg ih

theorem Flat.closed {D : X → Bool} (hd : Flat D) (x y z : X)
    (hx : D x) (hy : D y) (hz : D z) : D (tri x y z) := by
  induction hd with
  | full => rfl
  | cut hg _ ih =>
    simp only [Bool.and_eq_true] at hx hy hz ⊢
    exact ⟨by rw [hg,hx.1,hy.1,hz.1]; rfl, ih hx.2 hy.2 hz.2⟩

theorem Flat.outside {D : X → Bool} (hd : Flat D) {a f : X → Bool}
    (ha : Aff a) (hf : Flag f) :
    Flag (fun x => if D x then f x else a x) := by
  induction hd with
  | full => simpa using hf
  | @cut g D hg _ ih =>
    have e : (fun x => if g x && D x then f x else a x) =
        fun x => if !g x then a x else if D x then f x else a x := by
      funext x; cases q : g x <;> simp
    rw [e]
    exact .branch hg.flip ha ih

abbrev V (n : Nat) := Fin n → Bool
def nil : V 0 := Fin.elim0
def zeros (d : Nat) : V d := fun _ => false

variable {d : Nat}
def put (b : Bool) (z : V d) : V (d+1) := Fin.cases b z
def rest (z : V (d+1)) : V d := fun i => z i.succ

@[simp] theorem put_zero (b : Bool) (z : V d) : put b z 0 = b := rfl
@[simp] theorem put_succ (b : Bool) (z : V d) (i : Fin d) :
    put b z i.succ = z i := by simp [put]
@[simp] theorem rest_put (b : Bool) (z : V d) : rest (put b z) = z := by
  funext i; simp [rest]
@[simp] theorem put_rest (z : V (d+1)) : put (z 0) (rest z) = z := by
  funext i
  cases i using Fin.cases <;> simp [rest]
theorem nil_unique (z : V 0) : z = nil := by funext i; exact Fin.elim0 i

theorem Aff.putBit {f : X → Bool} {w : X → V d} (hf : Aff f) (hw : Aff w) :
    Aff (fun x => put (f x) (w x)) := by
  intro x y z
  dsimp only
  rw [hf,hw]; funext i; cases i using Fin.cases <;> simp

theorem Aff.atBit {f : X → V d} (hf : Aff f) (i : Fin d) :
    Aff (fun x => f x i) := by intro x y z; dsimp only; rw [hf]; rfl

theorem Aff.tail {f : X → V (d+1)} (hf : Aff f) : Aff (fun x => rest (f x)) := by
  intro x y z; dsimp only; rw [hf]; rfl

def val : (d : Nat) → V d → Nat
  | 0, _ => 0
  | d+1, v => (v 0).toNat * 2^d + val d (rest v)

@[simp] theorem val_put (b : Bool) (v : V d) :
    val (d+1) (put b v) = b.toNat * 2^d + val d v := by
  simp [val]

theorem val_lt (v : V d) : val d v < 2^d := by
  induction d with
  | zero => simp [val]
  | succ n ih =>
    rw [val,Nat.pow_succ]
    have h := ih (rest v)
    cases h0 : v 0 <;> simp <;> omega

def weight : (d : Nat) → (V d → Bool) → Nat
  | 0, f => (f nil).toNat
  | d+1, f => weight d (fun z => f (put false z)) + weight d (fun z => f (put true z))

def parity : (d : Nat) → (V d → Bool) → Bool
  | 0, f => f nil
  | d+1, f => parity d (fun z => f (put false z)) ^^ parity d (fun z => f (put true z))

theorem weight_le (f : V d → Bool) : weight d f ≤ 2^d := by
  induction d with
  | zero => simp [weight]; cases f nil <;> decide
  | succ n ih =>
    rw [weight,Nat.pow_succ]
    have h := ih (fun z => f (put false z))
    have k := ih (fun z => f (put true z))
    omega

theorem weight_const (b : Bool) :
    weight d (fun _ => b) = b.toNat * 2^d := by
  induction d with
  | zero => simp [weight]
  | succ n ih => simp only [weight,ih,Nat.pow_succ,← Nat.mul_assoc]; omega

@[simp] theorem parity_zero : parity d (fun _ => false) = false := by
  induction d <;> simp [parity, *]

theorem parity_add (f g : V d → Bool) :
    parity d (fun z => f z ^^ g z) = (parity d f ^^ parity d g) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [parity]
    rw [ih (fun z => f (put false z)) (fun z => g (put false z)),
        ih (fun z => f (put true z)) (fun z => g (put true z))]
    exact (by decide : ∀ a b c e : Bool, ((a ^^ b) ^^ (c ^^ e)) =
       ((a ^^ c) ^^ (b ^^ e))) _ _ _ _

end AffineCount
