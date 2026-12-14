import Answer

/-!
# The word conjecture attached to OEIS A137550

We read a word from the right in the recursion, so the list head is its
last letter. The final public list uses the original left-to-right order.
-/

namespace Barred

/-- For an appended positive b, test the last positive x before b,
    allowing exactly j zeros between them. The case j=0 is strict increase. -/
def Follows (b : Nat) (w : List Nat) : Prop :=
  ∀ (j x : Nat) (xs : List Nat), w = List.replicate j 0 ++ x :: xs →
    0 < x → b ≤ j ∨ x + j < b

/-- Bounds at every position, and the two conditions on successive positive letters. -/
def Word : List Nat → Prop
  | [] => True
  | x::xs => Word xs ∧ x ≤ xs.length ∧ (x = 0 ∨ Follows x xs)

def Callan (xs : List Nat) : Prop := Word xs.reverse

theorem follows_nil (b : Nat) : Follows b [] := by
  intro j x xs he
  cases j <;> simp [List.replicate_succ] at he

theorem follows_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) (xs : List Nat) :
    Follows b (a::xs) ↔ a < b := by
  constructor
  · intro h
    have := h 0 a xs rfl ha
    omega
  · intro h j x t he _
    cases j with
    | zero =>
      simp only [List.replicate_zero,List.nil_append,List.cons.injEq] at he
      omega
    | succ j =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at he
      omega

theorem follows_zero (b : Nat) (xs : List Nat) :
    Follows (b+1) (0::xs) ↔ Follows b xs := by
  constructor
  · intro h j x t he hx
    have := h (j+1) x t (by simp [List.replicate_succ,he]) hx
    omega
  · intro h j x t he hx
    cases j with
    | zero =>
      simp only [List.replicate_zero,List.nil_append,List.cons.injEq] at he
      omega
    | succ j =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at he
      have := h j x t he.2 hx
      omega

theorem follows_full {xs : List Nat} (hw : Word xs) : Follows xs.length xs := by
  induction xs with
  | nil => exact follows_nil _
  | cons a xs ih =>
    rw [List.length_cons]
    rw [Word] at hw
    by_cases h : a = 0
    · subst a
      exact (follows_zero _ _).mpr (ih hw.1)
    · apply (follows_pos (by omega : 0 < a) (by omega) _).mpr
      exact Nat.lt_succ_of_le hw.2.1

/-- Concatenate choices of the positive last letter from k down to one. -/
def positive : Nat → (Nat → List (List Nat)) → List (List Nat)
  | 0, _ => []
  | k+1, f => (f (k+1)).map ((k+1) :: ·) ++ positive k f

theorem positive_nil (k : Nat) (f : Nat → List (List Nat)) :
    [] ∉ positive k f := by
  induction k with
  | zero => simp [positive]
  | succ k ih => simp [positive,ih]

theorem positive_mem (k : Nat) (f : Nat → List (List Nat)) (a : Nat) (xs : List Nat) :
    a :: xs ∈ positive k f ↔ 1 ≤ a ∧ a ≤ k ∧ xs ∈ f a := by
  induction k with
  | zero =>
    simp only [positive,List.not_mem_nil,false_iff]
    rintro ⟨_,_,_⟩
    omega
  | succ k ih =>
    rw [positive,List.mem_append,ih]
    constructor
    · rintro (h|⟨ha,hl,hf⟩)
      · obtain ⟨ys,hy,eq⟩ := List.mem_map.mp h
        obtain ⟨he,he'⟩ := List.cons.inj eq
        subst a; subst ys
        exact ⟨by omega,by omega,hy⟩
      · exact ⟨ha,by omega,hf⟩
    · rintro ⟨ha,hl,hf⟩
      by_cases h : a = k+1
      · subst a
        exact Or.inl (List.mem_map.mpr ⟨xs,hf,rfl⟩)
      · exact Or.inr ⟨ha,by omega,hf⟩

theorem nodup_prepend (a : Nat) {xs : List (List Nat)} (h : xs.Nodup) :
    (xs.map (a :: ·)).Nodup := by
  refine List.Pairwise.map _ ?_ h
  intro x y hxy he
  exact hxy (List.cons.inj he).2

theorem positive_nodup (k : Nat) (f : Nat → List (List Nat)) (h : ∀ a, (f a).Nodup) :
    (positive k f).Nodup := by
  induction k with
  | zero => simp [positive]
  | succ k ih =>
    rw [positive,List.nodup_append]
    refine ⟨nodup_prepend _ (h _),ih,?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨xs,_,hxs⟩ := List.mem_map.mp hx
    subst x
    have := (positive_mem _ _ _ _).mp hy
    omega

/-- For a zero suffix, a sentinel of one resets to the whole smaller class. -/
def prior (n b : Nat) : Nat := if b = 1 then n else b-1

def column : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, b => (column n (prior n b)).map (0 :: ·) ++ positive (b-1) (column n)

theorem column_nodup (n b : Nat) : (column n b).Nodup := by
  induction n generalizing b with
  | zero => simp [column]
  | succ n ih =>
    rw [column,List.nodup_append]
    refine ⟨nodup_prepend _ (ih _),positive_nodup _ _ ih,?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨xs,_,hxs⟩ := List.mem_map.mp hx
    subst x
    have := (positive_mem _ _ _ _).mp hy
    omega

theorem prior_iff {n b : Nat} (hb : 1 ≤ b) {xs : List Nat}
    (le : xs.length = n) (hw : Word xs) :
    Follows (prior n b) xs ↔ Follows b (0::xs) := by
  by_cases h : b = 1
  · subst b
    have hf := follows_full hw
    rw [le] at hf
    rw [prior,if_pos rfl,follows_zero 0]
    have hz : Follows 0 xs := fun _ _ _ _ _ => Or.inl (Nat.zero_le _)
    exact iff_of_true hf hz
  · rw [prior,if_neg h]
    exact (follows_zero (b-1) xs).symm.trans (by rw [show b-1+1 = b by omega])

theorem column_mem (n b : Nat) (h0 : n = 0 ∨ 1 ≤ b) (h1 : b ≤ n) (xs : List Nat) :
    xs ∈ column n b ↔ xs.length = n ∧ Word xs ∧ Follows b xs := by
  induction n generalizing b xs with
  | zero =>
    cases xs with
    | nil => simp [column,Word,follows_nil]
    | cons x xs => simp [column]
  | succ n ih =>
    have hb : 1 ≤ b := by omega
    have hb' : n = 0 ∨ 1 ≤ prior n b := by unfold prior; split <;> omega
    have hp : prior n b ≤ n := by unfold prior; split <;> omega
    cases xs with
    | nil => simp [column,positive_nil]
    | cons a xs =>
      rw [column,List.mem_append,positive_mem]
      by_cases h : a = 0
      · subst a
        have z := ih _ hb' hp xs
        simp only [List.mem_map,List.cons.injEq, true_and, exists_eq_right,
          show ¬1 ≤ (0:Nat) by omega,false_and,or_false,z,
          List.length_cons,Nat.succ.injEq,Word,Nat.zero_le, true_or]
        constructor
        · rintro ⟨le,hw,hp'⟩
          exact ⟨le,⟨hw,trivial⟩,(prior_iff hb le hw).mp hp'⟩
        · rintro ⟨le,⟨hw,_⟩,hf⟩
          exact ⟨le,hw,(prior_iff hb le hw).mpr hf⟩
      · have ha : 0 < a := by omega
        have no : a :: xs ∉ (column n (prior n b)).map (0 :: ·) := by
          simp [Ne.symm h]
        rw [or_iff_right no, List.length_cons,Word,follows_pos ha hb]
        constructor
        · rintro ⟨_,hh,he⟩
          obtain ⟨le,hw,hf⟩ := (ih a (Or.inr ha) (by omega) xs).mp he
          exact ⟨by omega,⟨hw,by omega,Or.inr hf⟩,by omega⟩
        · rintro ⟨le,⟨hw,_,hf⟩,ab⟩
          exact ⟨ha,by omega,(ih a (Or.inr ha) (by omega) xs).mpr
            ⟨by omega,hw,hf.resolve_left h⟩⟩

def C (n b : Nat) : Int := ((column n b).length : Int)

theorem C_step (n b : Nat) : C (n+1) (b+2) =
    C n (b+1) + C n (b+1) + ((positive b (column n)).length : Int) := by
  have e : prior n (b+2) = b+1 := by unfold prior; split <;> omega
  have d : b+2-1 = b+1 := by omega
  unfold C
  rw [column,e,d,positive]
  simp only [List.length_append,List.length_map]
  omega

theorem triangle_C : Triangle C := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n
    unfold C
    rw [column]
    simp [prior,positive]
  · intro n
    rw [C_step (n+1) 0]
    simp only [positive,List.length_nil,Nat.zero_add]
    omega
  · intro n k hk hn
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ b, k=b+3 := ⟨k-3,by omega⟩
    rw [show b+3-1 = b+2 by omega,show b+3-2 = b+1 by omega,
      show m+1-1 = m by omega]
    have h := C_step m (b+1)
    rw [positive,List.length_append,List.length_map] at h
    have h' := C_step m b
    change C (m+1) (b+1+2) = _
    unfold C at *
    simp only [show b+1+1 = b+2 by rfl] at h
    omega

/-- The list of words, returned in the original order. -/
def words (n : Nat) : List (List Nat) := (column n n).map List.reverse

theorem words_nodup (n : Nat) : (words n).Nodup := by
  refine List.Pairwise.map _ ?_ (column_nodup n n)
  intro u v hne h
  apply hne
  simpa using congrArg List.reverse h

theorem words_mem (n : Nat) (xs : List Nat) :
    xs ∈ words n ↔ xs.length = n ∧ Callan xs := by
  have hm := column_mem n n (by omega) (Nat.le_refl _) xs.reverse
  have equiv : xs ∈ words n ↔ xs.reverse ∈ column n n := by
    constructor
    · intro h
      obtain ⟨ys,hy,eq⟩ := List.mem_map.mp h
      subst xs
      simpa using hy
    · intro h
      exact List.mem_map.mpr ⟨xs.reverse,h,List.reverse_reverse _⟩
  rw [equiv,hm]
  constructor
  · rintro ⟨hl,hw,_⟩
    exact ⟨by simpa using hl,hw⟩
  · rintro ⟨hl,hw⟩
    have hf := follows_full hw
    have e : xs.reverse.length = n := by simpa using hl
    rw [e] at hf
    exact ⟨e,hw,hf⟩

theorem equal_counts (n : Nat) : (objects n).length = (words n).length := by
  cases n with
  | zero => rw [diagonal]; rfl
  | succ n =>
    have h := (MO516096 triangle_C (n+1) (by omega)).2.2
    rw [words,List.length_map]
    unfold C at h
    omega

/-- Callan's counting conjecture including length zero. Each list is duplicate-free
    and characterized exactly by its defining predicate. -/
theorem A137550 (n : Nat) :
    (objects n).Nodup ∧
    (∀ xs, xs ∈ objects n ↔ Permutation n xs ∧ Avoid xs) ∧
    (words n).Nodup ∧
    (∀ xs, xs ∈ words n ↔ xs.length = n ∧ Callan xs) ∧
    (objects n).length = (words n).length :=
  ⟨nodup_objects n,mem_objects n,words_nodup n,words_mem n,equal_counts n⟩

#print axioms column_mem
#print axioms triangle_C
#print axioms A137550

end Barred
