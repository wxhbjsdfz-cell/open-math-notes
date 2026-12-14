import Init

/-!
# The literal barred pattern and the insertion criterion

All entries are positive. Zero as a prefix maximum means that the prefix
is empty. Zero as the next nonrecord means that no nonrecord remains.
-/

namespace Barred

/-- The original quantifiers. The chosen positions have values a,b,c, and the
    two positions completing them to a 31542 have values d,e in the middle list. -/
def Avoid (xs : List Nat) : Prop :=
  ∀ (l : List Nat) (a : Nat) (s : List Nat) (b : Nat) (m : List Nat)
    (c : Nat) (r : List Nat), xs = l ++ a :: (s ++ b :: (m ++ c :: r)) →
    b < c → c < a →
    ∃ (u : List Nat) (d : Nat) (v : List Nat) (e : Nat) (w : List Nat),
      m = u ++ d :: (v ++ e :: w) ∧ a < e ∧ e < d

def Pair (p : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => (∃ y ∈ xs, p < y ∧ y < x) ∨ Pair p xs

theorem pair_iff (p : Nat) (m : List Nat) :
    Pair p m ↔
    ∃ (u : List Nat) (d : Nat) (v : List Nat) (e : Nat) (w : List Nat),
      m = u ++ d :: (v ++ e :: w) ∧ p < e ∧ e < d := by
  induction m with
  | nil =>
    constructor
    · exact False.elim
    · rintro ⟨u,d,v,e,w,h,_⟩
      cases u <;> simp at h
  | cons x xs ih =>
    rw [Pair, ih]
    constructor
    · rintro (⟨y,hy,py,yx⟩ | ⟨u,d,v,e,w,h,pe,ed⟩)
      · obtain ⟨v,w,eq⟩ := List.append_of_mem hy
        exact ⟨[],x,v,y,w,by simp [eq],py,yx⟩
      · exact ⟨x::u,d,v,e,w,by simp [h],pe,ed⟩
    · rintro ⟨u,d,v,e,w,h,pe,ed⟩
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact Or.inl ⟨e,by simp [h.2],pe,by omega⟩
      | cons z us =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact Or.inr ⟨us,d,v,e,w,h.2,pe,ed⟩

theorem pair_lower {a p : Nat} {m : List Nat} (ha : a ≤ p) (h : Pair p m) :
    Pair a m := by
  obtain ⟨u,d,v,e,w,he,pe,ed⟩ := (pair_iff _ _).mp h
  exact (pair_iff _ _).mpr ⟨u,d,v,e,w,he,by omega,ed⟩

def peak (p : Nat) : List Nat → Nat
  | [] => p
  | x::xs => peak (max p x) xs

theorem peak_spec (p : Nat) (l : List Nat) :
    p ≤ peak p l ∧ (∀ x ∈ l, x ≤ peak p l) ∧ (peak p l = p ∨ peak p l ∈ l) := by
  induction l generalizing p with
  | nil => simp [peak]
  | cons x xs ih =>
    rw [peak]
    obtain ⟨le,bd,eq⟩ := ih (max p x)
    refine ⟨by omega, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      · exact bd y hy
    · simp only [List.mem_cons]
      rcases eq with eq | mem
      · omega
      · exact Or.inr (Or.inr mem)

def Safe (p b : Nat) (ys : List Nat) : Prop :=
  ∀ (m : List Nat) (c : Nat) (r : List Nat),
    ys = m ++ c :: r → b < c → c < p → Pair p m

def Good (p : Nat) (xs : List Nat) : Prop :=
  ∀ (l : List Nat) (b : Nat) (ys : List Nat),
    xs = l ++ b :: ys → Safe (peak p l) b ys

theorem good_zero (xs : List Nat) : Good 0 xs ↔ Avoid xs := by
  constructor
  · intro h l a s b m c r eq bc ca
    have hm := (peak_spec 0 (l ++ a :: s)).2.1 a (by simp)
    have hs := h (l ++ a :: s) b (m ++ c :: r) (by simpa using eq)
    exact (pair_iff a m).mp (pair_lower hm (hs m c r rfl bc (by omega)))
  · intro h l b ys eq m c r eq' bc cp
    have hm : peak 0 l ∈ l := (peak_spec 0 l).2.2.resolve_left (by omega)
    obtain ⟨u,v,hu⟩ := List.append_of_mem hm
    apply (pair_iff _ _).mpr
    apply h u (peak 0 l) v b m c r _ bc cp
    rw [eq,eq']
    exact (congrArg (· ++ b :: (m ++ c :: r)) hu).trans (by simp)

@[simp] theorem good_nil (p : Nat) : Good p [] := by
  intro l b ys h
  cases l <;> simp at h

theorem good_cons (p b : Nat) (ys : List Nat) :
    Good p (b::ys) ↔ Safe p b ys ∧ Good (max p b) ys := by
  constructor
  · intro h
    refine ⟨h [] b ys rfl, ?_⟩
    intro l c r he
    exact h (b::l) c r (by simp [he])
  · rintro ⟨hb,hy⟩ l c r he
    cases l with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      simpa only [peak, ← he.1, ← he.2] using hb
    | cons x xs =>
      simp only [List.cons_append,List.cons.injEq] at he
      rw [peak, ← he.1]
      exact hy xs c r he.2

/-- Compare cuts in the same list, recording the possibly empty intervening list. -/
theorem cuts {α : Type} {l r u v : List α} {a b : α} (h : l ++ a :: r = u ++ b :: v) :
    (l = u ∧ a = b ∧ r = v) ∨
    (∃ t, u = l ++ a :: t ∧ r = t ++ b :: v) ∨
    (∃ t, l = u ++ b :: t ∧ v = t ++ a :: r) := by
  induction l generalizing u with
  | nil =>
    cases u with
    | nil => exact Or.inl ⟨rfl, List.cons.inj h⟩
    | cons x xs =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
      exact Or.inr (Or.inl ⟨xs,by simp [h.1],h.2⟩)
  | cons y ys ih =>
    cases u with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
      exact Or.inr (Or.inr ⟨ys,by simp [h.1],h.2.symm⟩)
    | cons x xs =>
      simp only [List.cons_append,List.cons.injEq] at h
      rcases ih h.2 with ⟨he,ha,hr⟩|⟨t,ht,hr⟩|⟨t,ht,hv⟩
      · exact Or.inl ⟨by simp [he,h.1],ha,hr⟩
      · exact Or.inr (Or.inl ⟨t,by simp [ht,h.1],hr⟩)
      · exact Or.inr (Or.inr ⟨t,by simp [ht,h.1],hv⟩)

theorem pair_insert {p a : Nat} (ha : a ≤ p) (l r : List Nat) :
    Pair p (l ++ a :: r) ↔ Pair p (l ++ r) := by
  induction l with
  | nil =>
    simp only [List.nil_append,Pair]
    constructor
    · rintro (⟨y,_,_,_⟩ | h)
      · omega
      · exact h
    · exact Or.inr
  | cons x xs ih =>
    simp only [List.cons_append,Pair,ih,List.mem_append,List.mem_cons]
    constructor
    · rintro (⟨y,hy,py,yx⟩ | h)
      · refine Or.inl ⟨y,?_,py,yx⟩
        rcases hy with h|h|h
        · exact Or.inl h
        · omega
        · exact Or.inr h
      · exact Or.inr h
    · rintro (⟨y,hy,py,yx⟩ | h)
      · exact Or.inl ⟨y,hy.imp_right Or.inr,py,yx⟩
      · exact Or.inr h

theorem split_one {l r m w : List Nat} {c : Nat} (eq : l ++ r = m ++ c :: w) :
    (∃ t, m = l ++ t ∧ r = t ++ c :: w) ∨
    (∃ t, l = m ++ c :: t ∧ w = t ++ r) := by
  induction l generalizing m with
  | nil => exact Or.inl ⟨m,rfl,eq⟩
  | cons x xs ih =>
    cases m with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at eq
      exact Or.inr ⟨xs,by simp [eq.1],eq.2.symm⟩
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq] at eq
      rcases ih eq.2 with ⟨t,ht,hr⟩|⟨t,ht,hw⟩
      · exact Or.inl ⟨t,by simp [eq.1,ht],hr⟩
      · exact Or.inr ⟨t,by simp [eq.1,ht],hw⟩

theorem safe_insert {p b a : Nat} (hb : a < b)
    (l r : List Nat) : Safe p b (l ++ a :: r) ↔ Safe p b (l ++ r) := by
  constructor
  · intro h m c w he bc cp
    have ap : a ≤ p := by omega
    rcases split_one he with ⟨t,ht,hr⟩|⟨t,ht,_⟩
    · rw [ht]
      exact (pair_insert ap l t).mp (h (l ++ a :: t) c w (by simp [hr]) bc cp)
    · exact h m c (t ++ a :: r) (by simp [ht]) bc cp
  · intro h m c w eq bc cp
    rcases cuts eq with ⟨_,ac,_⟩ | ⟨t,ht,hr⟩ | ⟨t,ht,_⟩
    · omega
    · rw [ht, pair_insert (by omega : a ≤ p)]
      exact h (l ++ t) c w (by simp [hr]) bc cp
    · exact h m c (t ++ r) (by simp [ht]) bc cp

abbrev Large (a : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, a < x

def nxt (p : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => if x < p then x else nxt x xs

abbrev Allowed (p y : Nat) : Prop := y = 0 ∨ p < y

def Guard (p q : Nat) (ys : List Nat) : Prop :=
  ∀ (l : List Nat) (c : Nat) (r : List Nat),
    ys = l ++ c :: r → c < p → Pair p (q :: l)

theorem safe_guard (p a : Nat) (ys : List Nat) (hs : Large a ys) :
    Safe p a ys ↔ Guard p p ys := by
  constructor
  · intro h l c r eq cp
    exact Or.inr (h l c r eq (hs c (by simp [eq])) cp)
  · intro h l c r eq _ cp
    have hp := h l c r eq cp
    rw [Pair] at hp
    rcases hp with ⟨y,_,_,_⟩ | hh
    · omega
    · exact hh

theorem pair_record {q x : Nat} (hqx : q ≤ x) (p : Nat) (l : List Nat) :
    Pair p (q::x::l) ↔ Pair p (x::l) := by
  rw [Pair]
  constructor
  · rintro (⟨y,hy,py,yq⟩ | h)
    · rcases List.mem_cons.mp hy with e|e
      · omega
      · exact Or.inl ⟨y,e,py,by omega⟩
    · exact h
  · exact Or.inr

theorem guard_iff {p q : Nat} (hp : p ≤ q) (ys : List Nat) (hpos : Large 0 ys)
    (hdis : p ∉ ys) : Guard p q ys ↔ Allowed p (nxt q ys) := by
  induction ys generalizing q with
  | nil =>
    simp only [nxt, Allowed, true_or, iff_true]
    intro l c r eq
    cases l <;> simp at eq
  | cons x xs ih =>
    have xpos := hpos x (by simp)
    have xne : x ≠ p := by intro e; exact hdis (by simp [e])
    rw [nxt]
    by_cases h : x < q
    · rw [if_pos h]
      constructor
      · intro hg
        by_cases hl : x < p
        · have hh := hg [] x xs rfl hl
          simp [Pair] at hh
        · exact Or.inr (by omega)
      · intro ho l c r eq cp
        have px : p < x := by unfold Allowed at ho; omega
        cases l with
        | nil => simp only [List.nil_append,List.cons.injEq] at eq; omega
        | cons t ts =>
          simp only [List.cons_append,List.cons.injEq] at eq
          exact Or.inl ⟨t,by simp,by omega,by omega⟩
    · rw [if_neg h, ← ih (by omega) (fun y hy => hpos y (by simp [hy]))
        (fun hm => hdis (List.mem_cons_of_mem _ hm))]
      constructor
      · intro hg l c r eq cp
        exact (pair_record (by omega : q ≤ x) p l).mp (hg (x::l) c r (by simp [eq]) cp)
      · intro hg l c r eq cp
        cases l with
        | nil => simp only [List.nil_append,List.cons.injEq] at eq; omega
        | cons y ys =>
          simp only [List.cons_append,List.cons.injEq] at eq
          rw [← eq.1]
          exact Or.inr (hg ys c r eq.2 cp)

theorem small_prefix {a : Nat} {xs : List Nat} (h : Large a xs) :
    Good a xs ↔ Good 0 xs := by
  cases xs with
  | nil => simp
  | cons x ys =>
    have hx := h x (by simp)
    rw [good_cons, good_cons, Nat.max_eq_right (by omega : a ≤ x),
      Nat.max_eq_right (Nat.zero_le x)]
    have e (p : Nat) (hp : p ≤ a) : Safe p x ys := by
      intro m c r _ _ _
      omega
    simp only [e a (by omega), e 0 (by omega)]

theorem good_insert {p a : Nat} {l r : List Nat} (hp : p = 0 ∨ a < p)
    (hs : Large a (l ++ r)) (hd : (l ++ r).Nodup) (hne : p ∉ l ++ r) :
    Good p (l ++ a :: r) ↔ Good p (l ++ r) ∧ Allowed (peak p l) (nxt (peak p l) r) := by
  induction l generalizing p with
  | nil =>
    simp only [List.nil_append, peak] at *
    rw [good_cons, safe_guard p a r hs, guard_iff (Nat.le_refl p) r
      (fun x hx => Nat.lt_of_le_of_lt (Nat.zero_le a) (hs x hx)) hne]
    rcases hp with rfl|h
    · rw [Nat.max_eq_right (Nat.zero_le a),small_prefix hs, and_comm]
    · rw [Nat.max_eq_left (by omega : a ≤ p),and_comm]
  | cons x xs ih =>
    simp only [List.cons_append] at *
    have hx := hs x (by simp)
    have hsub : Large a (xs ++ r) := fun y hy => hs y (List.mem_cons_of_mem x hy)
    have hd' := List.nodup_cons.mp hd
    have hne' : max p x ∉ xs ++ r := by
      by_cases he : p ≤ x
      · rw [Nat.max_eq_right he]; exact hd'.1
      · rw [Nat.max_eq_left (by omega : x ≤ p)]
        exact fun h => hne (List.mem_cons_of_mem x h)
    rw [good_cons, good_cons, safe_insert hx, peak, ih (Or.inr (by omega)) hsub hd'.2 hne',
      and_assoc]

theorem avoid_insert {a : Nat} {l r : List Nat} (hs : Large a (l ++ r))
    (hd : (l ++ r).Nodup) :
    Avoid (l ++ a :: r) ↔ Avoid (l ++ r) ∧ Allowed (peak 0 l) (nxt (peak 0 l) r) := by
  rw [← good_zero, ← good_zero, good_insert (Or.inl rfl) hs hd
    (fun hm => Nat.not_lt_zero _ (hs 0 hm))]

end Barred
