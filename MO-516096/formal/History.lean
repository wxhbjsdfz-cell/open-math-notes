import Init

/-!
# Counting histories by the triangle in MathOverflow 516096

A state (a,bs) means that the first group has a+1 gaps. Its gap zero is
the front move. The secondary groups have sizes bs. We prove
the recurrence directly by separating the last group, independently of
the word bijection in the paper.
-/

namespace Barred

abbrev State := Nat × List Nat
abbrev SeqN := Nat → Nat

def down : Nat → List Nat
  | 0 => []
  | n+1 => (n+1) :: down n

def edits : List Nat → List (List Nat)
  | [] => []
  | r :: rs => (down r).map (· :: rs) ++ (edits rs).map (r :: ·)

def moves (s : State) : List State :=
  (s.1+1, s.2) :: ((down s.1).map (fun r => (0, r :: s.2)) ++
                         (edits s.2).map (fun bs => (s.1, bs)))

def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

@[simp] theorem total_nil {α : Type} (f : α → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons {α : Type} (a : α) (xs : List α) (f : α → Nat) :
    total (a :: xs) f = f a + total xs f := by simp [total]

@[simp] theorem total_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun a => f (g a)) := by simp [total, Function.comp_def]

@[simp] theorem total_append {α : Type} (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by simp [total]

theorem total_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ a ∈ xs, f a = g a) : total xs f = total xs g := by
  unfold total
  exact congrArg List.sum (List.map_congr_left h)

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [total_cons, ih]; omega

theorem total_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun a => total ys (f a)) = total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil =>
    simp only [total_nil]
    induction ys with
    | nil => rfl
    | cons b ys ih => rw [total_cons, Nat.zero_add]; exact ih
  | cons a xs ih => simp only [total_cons, ih, total_add]

def H : Nat → State → Nat
  | 0, _ => 1
  | n+1, s => total (moves s) (H n)

def A (n : Nat) : Nat := H n (0, [])

def addLast (r : Nat) (s : State) : State := (s.1, s.2 ++ [r])

theorem edits_last (bs : List Nat) (r : Nat) :
    edits (bs ++ [r]) = (edits bs).map (· ++ [r]) ++ (down r).map (fun j => bs ++ [j]) := by
  induction bs with
  | nil => simp [edits]
  | cons b bs ih =>
    simp [edits, ih, List.map_map, Function.comp_def, List.append_assoc]

theorem moves_last (s : State) (r : Nat) :
    moves (addLast r s) =
      (moves s).map (addLast r) ++ (down r).map (fun j => addLast j s) := by
  rcases s with ⟨a,bs⟩
  simp [moves, addLast, edits_last, List.map_map, Function.comp_def, List.append_assoc]

def shift (X : SeqN) : SeqN := fun i => X (i+1)

/-- The independent last group of size r can be left alone or updated. -/
def U : Nat → Nat → SeqN → Nat
  | 0, _, X => X 0
  | n+1, r, X => U n r (shift X) + total (down r) (fun j => U n j X)

theorem U_total {α : Type} (xs : List α) (f : α → SeqN) (n r : Nat) :
    U n r (fun i => total xs (fun a => f a i)) = total xs (fun a => U n r (f a)) := by
  induction n generalizing f r with
  | zero => rfl
  | succ n ih =>
    simp only [U, ih, total_add]
    congr 1
    · exact ih (fun a => shift (f a)) r
    · exact total_comm (down r) xs (fun j a => U n j (f a))

theorem H_last (n : Nat) (s : State) (r : Nat) :
    H n (addLast r s) = U n r (fun i => H i s) := by
  induction n generalizing s r with
  | zero => rfl
  | succ n ih =>
    rw [H, moves_last, total_append, total_map, total_map, U]
    have sh : shift (fun i => H i s) = (fun i => total (moves s) (fun b => H i b)) := by
      funext i
      rfl
    rw [sh, U_total (moves s) (fun b i => H i b)]
    simp only [ih]

/-- B extends a run of front moves, or starts a new independent last group. -/
def B : Nat → Nat → SeqN → Nat
  | 0, _, X => X 0
  | n+1, a, X => B n (a+1) X + total (down a) (fun r => U n r X)

theorem H_first (n a : Nat) : H n (a, []) = B n a A := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have split (r : Nat) : H n (0, [r]) = U n r A := H_last n (0, []) r
    simp [H, moves, B, edits, split, ih]

theorem A_diag (n : Nat) : A (n+1) = B n 1 A := by
  rw [A, H_first, B]
  simp [down]

theorem B_forward (n a : Nat) (X : SeqN) :
    B (n+1) (a+1) X + B n (a+1) X = B (n+1) a X + B n (a+1+1) X + U n (a+1) X := by
  simp only [B, down, total_cons]
  omega

/-- The discrete derivative in a satisfies a shifted recursion.
    Written additively so the statement also certifies nonnegativity. -/
theorem B_difference (n a : Nat) (X : SeqN) :
    B (n+1) (a+1) X + B n a (shift X) =
      B (n+1) a X + B n (a+1) X + B n (a+1) (shift X) := by
  induction n generalizing a with
  | zero => simp only [B, down, total_cons, U]; omega
  | succ n ih =>
    have h := B_forward (n+1) a X
    have h' := B_forward n a (shift X)
    have i := ih (a+1)
    have e : U (n+1) (a+1) X + B n (a+1+1) X =
        U n (a+1) (shift X) + B (n+1) (a+1) X := by
      rw [U,B]; omega
    omega

/-- D(j,k) is row j+k+1, column k+1. -/
def D (j k : Nat) : Nat := B k 1 (fun i => A (i+j))

theorem D_start (j : Nat) : D j 0 = A j := by simp [D, B]
theorem D_two (j : Nat) : D j 1 = 2 * D j 0 := by
  simp [D, B, U, down]; omega
theorem D_diag (k : Nat) : D 0 k = A (k+1) := by simp [D, A_diag k]

theorem D_step (j k : Nat) :
    D j (k+1+1) + D (j+1) k = D (j+1) (k+1) + 2 * D j (k+1) := by
  let X : SeqN := fun i => A (i+j)
  have sh : shift X = (fun i => A (i+(j+1))) := by
    funext i; unfold shift X; congr 1; omega
  have h := B_difference (k+1) 0 X
  have z (m : Nat) (Y : SeqN) : B (m+1) 0 Y = B m 1 Y := by simp [B, down]
  rw [z k, z (k+1), sh, Nat.zero_add] at h
  unfold D
  unfold X at h
  omega

def T (n b : Nat) : Nat := if b = 0 then 1 else D (n-b) (b-1)

theorem T_diag (n : Nat) : T n n = A n := by
  cases n with
  | zero => rfl
  | succ n => simp [T, D_diag]

theorem T_one (n : Nat) : T (n+1) 1 = T n n := by rw [T_diag]; simp [T,D_start]

theorem T_two (n : Nat) : T (n+2) 2 = 2 * T (n+1) 1 := by simp [T, D_two]

theorem T_step (n b : Nat) (hb : 3 ≤ b) (hn : b ≤ n) :
    T n b + T (n-1) (b-2) = T n (b-1) + 2 * T (n-1) (b-1) := by
  have h := D_step (n-b) (b-3)
  rw [show b-3+1+1 = b-1 by omega, show b-3+1 = b-2 by omega] at h
  simp only [T, if_neg (show b ≠ 0 by omega), if_neg (show b-1 ≠ 0 by omega),
    if_neg (show b-2 ≠ 0 by omega), show n-1-(b-2) = n-b+1 by omega,
    show n-(b-1) = n-b+1 by omega, show n-1-(b-1) = n-b by omega,
    show b-2-1 = b-3 by omega, show b-1-1 = b-2 by omega]
  exact h

end Barred
