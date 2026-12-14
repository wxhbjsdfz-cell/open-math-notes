import Profiles

/-!
# From an enumeration without duplicates to the original recurrence

The permutation list starts with [] and inserts n,n-1,...,1 in all
positions. We prove both its membership characterization and nodup,
then take the length of its sublist satisfying the original predicate.
-/

namespace Barred

def gen : Nat → List Nat → List (List Nat)
  | 0, xs => [xs]
  | n+1, xs => (gaps xs).flatMap (fun c => gen n (insertAt (n+1) c))

def upper (n : Nat) (xs : List Nat) := xs.filter (fun x => decide (n < x))

def Permutation (n : Nat) (ys : List Nat) : Prop :=
  ys.Nodup ∧ ∀ x, x ∈ ys ↔ 1 ≤ x ∧ x ≤ n

theorem upper_large {n : Nat} {xs : List Nat} (hs : Large n xs) : upper n xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hs x (by simp)
    have h : Large n xs := fun y hy => hs y (List.mem_cons_of_mem x hy)
    simp [upper, hx, show xs.filter (fun x => decide (n < x)) = xs from ih h]

theorem upper_step (n : Nat) (xs : List Nat) :
    upper (n+1) (upper n xs) = upper (n+1) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold upper at *
    by_cases h : n+1 < x
    · simp [h, show n < x by omega,ih]
    · by_cases h' : n < x <;> simp [h,h',ih]

theorem upper_absent {n : Nat} {xs : List Nat} (hn : n+1 ∉ xs) :
    upper n xs = upper (n+1) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : n+1 ≠ x := fun e => hn (by simp [e])
    have hs : n+1 ∉ xs := fun h => hn (List.mem_cons_of_mem x h)
    have h := ih hs
    have step (k : Nat) : upper k (x::xs) = (if k < x then x::upper k xs else upper k xs) := by
      by_cases hh : k < x <;> simp [upper,hh]
    rw [step,step,h]
    by_cases hi : n < x
    · rw [if_pos hi,if_pos (by omega : n+1 < x)]
    · rw [if_neg hi,if_neg (by omega : ¬ n+1 < x)]

theorem insert_props {xs : List Nat} {n : Nat} (hs : Large (n+1) xs)
    (hd : xs.Nodup) {c : Cut} (hc : c ∈ gaps xs) :
    Large n (insertAt (n+1) c) ∧ (insertAt (n+1) c).Nodup ∧
    upper (n+1) (insertAt (n+1) c) = xs ∧
    (∀ y, y ∈ insertAt (n+1) c ↔ y = n+1 ∨ y ∈ xs) := by
  obtain ⟨l,r⟩ := c
  have eq := (mem_gaps _ _).mp hc
  subst xs
  have h1 : Large (n+1) l := fun y hy => hs y (List.mem_append_left r hy)
  have h2 : Large (n+1) r := fun y hy => hs y (List.mem_append_right l hy)
  have n1 : n+1 ∉ l := fun h => Nat.lt_irrefl _ (h1 _ h)
  have n2 : n+1 ∉ r := fun h => Nat.lt_irrefl _ (h2 _ h)
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy
    simp only [insertAt,List.mem_append,List.mem_cons] at hy
    rcases hy with h|h|h
    · have := h1 y h; omega
    · omega
    · have := h2 y h; omega
  · simp only [insertAt]
    have hl := List.nodup_append.mp hd
    refine List.nodup_append.mpr ⟨hl.1,List.nodup_cons.mpr ⟨n2,hl.2.1⟩,?_⟩
    intro y hy z hz
    rcases List.mem_cons.mp hz with h|h
    · intro e; apply n1; rw [← h,← e]; exact hy
    · exact hl.2.2 y hy z h
  · have a := upper_large h1
    have b := upper_large h2
    unfold upper at *
    simp [insertAt,List.filter_append,a,b]
  · intro y
    simp only [insertAt,List.mem_append,List.mem_cons]
    exact or_left_comm

theorem gen_spec (n : Nat) (xs : List Nat) (hs : Large n xs) (hd : xs.Nodup)
    (ys : List Nat) (hy : ys ∈ gen n xs) :
    ys.Nodup ∧ upper n ys = xs ∧
      (∀ z, z ∈ ys ↔ (1 ≤ z ∧ z ≤ n) ∨ z ∈ xs) := by
  induction n generalizing xs with
  | zero =>
    simp only [gen,List.mem_singleton] at hy
    subst ys
    refine ⟨hd,upper_large hs,?_⟩
    intro z
    have : ¬(1 ≤ z ∧ z ≤ 0) := by omega
    simp only [this,false_or]
  | succ n ih =>
    obtain ⟨c,hc,hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨hs',hd',hu',hm'⟩ := insert_props hs hd hc
    obtain ⟨h1,h2,h3⟩ := ih _ hs' hd' hy'
    refine ⟨h1,?_,?_⟩
    · rw [← upper_step n ys,h2,hu']
    · intro z
      rw [h3,hm']
      by_cases hz : z ∈ xs
      · simp only [hz,or_true]
      · simp only [hz,or_false]
        omega

theorem gen_complete {ys : List Nat} (hd : ys.Nodup) (hs : Large 0 ys)
    (n : Nat) (hm : ∀ z, 1 ≤ z → z ≤ n → z ∈ ys) :
    ys ∈ gen n (upper n ys) := by
  induction n with
  | zero => simp [gen, upper_large hs]
  | succ n ih =>
    have prev := ih (fun z hz ht => hm z hz (by omega))
    obtain ⟨l,r,eq⟩ := List.append_of_mem (hm (n+1) (by omega) (by omega))
    subst ys
    have h : n+1 ∉ l ++ r := by
      have hh := List.nodup_append.mp hd
      intro hmem
      rcases List.mem_append.mp hmem with h|h
      · exact hh.2.2 (n+1) h (n+1) (by simp) rfl
      · exact (List.nodup_cons.mp hh.2.1).1 h
    have hl := upper_absent (n:=n) (xs:=l) (fun hh => h (List.mem_append_left _ hh))
    have hr := upper_absent (n:=n) (xs:=r) (fun hh => h (List.mem_append_right _ hh))
    refine List.mem_flatMap.mpr ⟨(upper n l, upper n r), (mem_gaps _ _).mpr ?_,?_⟩
    · rw [show upper (n+1) (l ++ (n+1)::r) = upper (n+1) l ++ upper (n+1) r by
        simp [upper, List.filter_append]]
      simp only [hl,hr]
    · simpa [upper,List.filter_append,insertAt] using prev

theorem mem_gen (n : Nat) (ys : List Nat) : ys ∈ gen n [] ↔ Permutation n ys := by
  constructor
  · intro hy
    obtain ⟨hd,_,hm⟩ := gen_spec n [] (by simp [Large]) (by simp) _ hy
    exact ⟨hd,by simpa using hm⟩
  · rintro ⟨hd,hm⟩
    have hs : Large 0 ys := fun z hz => ((hm z).mp hz).1
    have h := gen_complete hd hs n (fun z hz ht => (hm z).mpr ⟨hz,ht⟩)
    have hu : upper n ys = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      have h' := List.mem_filter.mp hz
      have := ((hm z).mp h'.1).2
      have := of_decide_eq_true h'.2
      omega
    rwa [hu] at h

theorem nodup_gaps (xs : List Nat) : (gaps xs).Nodup := by
  induction xs with
  | nil => simp [gaps]
  | cons x xs ih =>
    rw [gaps,List.nodup_cons]
    constructor
    · simp
    · refine List.Pairwise.map _ ?_ ih
      rintro ⟨u,v⟩ ⟨s,t⟩ hne he
      apply hne
      simpa using he

theorem insert_inj {a : Nat} {xs : List Nat} (hs : Large a xs)
    {c d : Cut} (hc : c ∈ gaps xs) (hd : d ∈ gaps xs)
    (he : insertAt a c = insertAt a d) : c = d := by
  have hn : a ∉ xs := fun h => Nat.lt_irrefl _ (hs a h)
  have h1 := (mem_gaps _ _).mp hc
  have h2 := (mem_gaps _ _).mp hd
  rcases cuts he with ⟨e,_,r⟩ | ⟨t,ht,_⟩ | ⟨t,ht,_⟩
  · exact Prod.ext e r
  · exact False.elim (hn (by rw [← h2,ht]; simp))
  · exact False.elim (hn (by rw [← h1,ht]; simp))

theorem flat_unique {α β : Type} {xs : List α} (h : xs.Nodup) (f : α → List β)
    (hd : ∀ a ∈ xs, (f a).Nodup)
    (sep : ∀ a ∈ xs, ∀ b ∈ xs, ∀ y ∈ f a, y ∈ f b → a = b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hh := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hd _ (by simp), ih hh.2 (fun b hb => hd b (List.mem_cons_of_mem _ hb))
      (fun b hb c hc => sep b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)),?_⟩
    intro y hy z hz eq
    subst z
    obtain ⟨b,hb,hy'⟩ := List.mem_flatMap.mp hz
    have e := sep a (by simp) b (List.mem_cons_of_mem _ hb) y hy hy'
    exact hh.1 (by rw [e]; exact hb)

theorem nodup_gen (n : Nat) (xs : List Nat) (hs : Large n xs) (hd : xs.Nodup) :
    (gen n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [gen]
  | succ n ih =>
    rw [gen]
    apply flat_unique (nodup_gaps _)
    · intro c hc
      obtain ⟨hs',hd',_⟩ := insert_props hs hd hc
      exact ih _ hs' hd'
    · intro c hc d hd' y hy hy'
      obtain ⟨hs₁,hd₁,_⟩ := insert_props hs hd hc
      obtain ⟨hs₂,hd₂,_⟩ := insert_props hs hd hd'
      exact insert_inj hs hc hd' ((gen_spec n _ hs₁ hd₁ y hy).2.1.symm.trans
        (gen_spec n _ hs₂ hd₂ y hy').2.1)

section
open Classical

noncomputable def allowedList (ps : List (List Nat)) : List (List Nat) :=
  ps.filter (fun xs => decide (Avoid xs))

noncomputable def objects (n : Nat) : List (List Nat) := allowedList (gen n [])

theorem count_flat {α : Type} (xs : List α) (f : α → List (List Nat)) :
    (allowedList (xs.flatMap f)).length = total xs (fun a => (allowedList (f a)).length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold allowedList at *
    simp only [List.flatMap_cons,List.filter_append,List.length_append,ih,total_cons]

theorem total_collect {α β : Type} (xs : List α) (ok : α → Prop)
    (g : α → β) (f : β → Nat) :
    total (collect xs ok g) f = total xs (fun a => if ok a then f (g a) else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : ok a <;> simp [collect_cons,h,ih]

theorem count_gen (n : Nat) (xs : List Nat) (hs : Large n xs) (hd : xs.Nodup) :
    (allowedList (gen n xs)).length = if Avoid xs then H n (state xs) else 0 := by
  induction n generalizing xs with
  | zero => by_cases h : Avoid xs <;> simp [gen,allowedList,h,H]
  | succ n ih =>
    rw [gen,count_flat]
    have step (c : Cut) (hc : c ∈ gaps xs) :
        (allowedList (gen n (insertAt (n+1) c))).length =
        if Avoid xs ∧ openAt 0 c then H n (state (insertAt (n+1) c)) else 0 := by
      obtain ⟨hs',hd',_⟩ := insert_props hs hd hc
      rw [ih _ hs' hd']
      have eq := (mem_gaps _ _).mp hc
      have iff : Avoid (insertAt (n+1) c) ↔ Avoid xs ∧ openAt 0 c := by
        rw [← eq]
        exact avoid_insert (by rwa [eq]) (by rwa [eq])
      simp only [iff]
    rw [total_congr step]
    by_cases h : Avoid xs
    · rw [if_pos h,H,← profile_moves (Nat.succ_pos n) hs,total_collect]
      simp only [h,true_and]
    · simp only [h,false_and,if_false]
      generalize gaps xs = gs
      induction gs <;> simp_all

theorem nodup_objects (n : Nat) : (objects n).Nodup := by
  exact List.Nodup.sublist List.filter_sublist (nodup_gen n [] (by simp [Large]) (by simp))

theorem mem_objects (n : Nat) (xs : List Nat) :
    xs ∈ objects n ↔ Permutation n xs ∧ Avoid xs := by
  simp [objects,allowedList,mem_gen]

theorem diagonal (n : Nat) : (objects n).length = T n n := by
  have h : Avoid [] := (good_zero _).mp (good_nil _)
  rw [objects,count_gen _ _ (by simp [Large]) (by simp),if_pos h,T_diag]
  rfl

/-- The original array is integer-valued. Subtraction is ordinary integer subtraction. -/
def Triangle (t : Nat → Nat → Int) : Prop :=
  t 1 1 = 1 ∧
  (∀ n, t (n+2) 1 = t (n+1) (n+1)) ∧
  (∀ n, t (n+2) 2 = 2 * t (n+1) 1) ∧
  (∀ n k, 3 ≤ k → k ≤ n →
    t n k = t n (k-1) + 2 * t (n-1) (k-1) - t (n-1) (k-2))

theorem triangle_T : Triangle (fun n k => (T n k : Int)) := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n; exact congrArg Int.ofNat (T_one (n+1))
  · intro n; dsimp only; rw [T_two]; simp
  · intro n k hk hn
    dsimp only
    have h := T_step n k hk hn
    omega

theorem triangle_unique {t : Nat → Nat → Int} (h : Triangle t)
    (n k : Nat) (hk : 1 ≤ k) (hn : k ≤ n) : t n k = (T n k : Int) := by
  obtain ⟨h11,h1,h2,h3⟩ := h
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have : k = 1 := by omega
      subst k
      exact h11.trans triangle_T.1.symm
    | succ n =>
      induction k using Nat.strongRecOn with
      | ind k ik =>
        by_cases e : k = 1
        · subst k
          rw [h1, ih (n+1) (by omega) (by omega)]
          exact (triangle_T.2.1 n).symm
        by_cases f : k = 2
        · subst k
          rw [h2, ih 1 (by omega) (by omega)]
          exact (triangle_T.2.2.1 n).symm
        have hge : 3 ≤ k := by omega
        have ts := triangle_T.2.2.2 _ _ hge hn
        dsimp only at ts
        rw [h3 _ _ hge hn, ts,ik (k-1) (by omega) (by omega) (by omega),
          show n+1+1-1 = n+1 by omega,ih (k-1) (by omega) (by omega),ih (k-2) (by omega) (by omega)]

/-- Every solution of the posted recurrence has exactly the required diagonal.
    The list is duplicate-free and contains exactly the permutations specified
    by the original five-position witness condition. -/
theorem MO516096 {t : Nat → Nat → Int} (ht : Triangle t) (n : Nat) (hn : 1 ≤ n) :
    (objects n).Nodup ∧
    (∀ xs, xs ∈ objects n ↔ Permutation n xs ∧ Avoid xs) ∧
    ((objects n).length : Int) = t n n := by
  refine ⟨nodup_objects n,mem_objects n,?_⟩
  rw [diagonal,triangle_unique ht n n hn (by omega)]

end

#print axioms avoid_insert
#print axioms profile_moves
#print axioms triangle_T
#print axioms diagonal
#print axioms MO516096

end Barred
