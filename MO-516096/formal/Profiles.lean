import History
import Pattern

/-!
# Active gaps and their group sizes

A profile records the first nonrecord to the right and the sizes of the
groups beginning at the current gap. The top-level state leaves out gap
zero. A nonrecord contributes a separator. Empty secondary groups are dropped.
-/
namespace Barred

abbrev Cut := List Nat × List Nat
abbrev Profile := Nat × State

def gaps : List Nat → List Cut
  | [] => [([],[])]
  | x :: xs => ([], x::xs) :: (gaps xs).map (fun c => (x::c.1,c.2))

def insertAt (a : Nat) (c : Cut) : List Nat := c.1 ++ a :: c.2

def openAt (p : Nat) (c : Cut) : Prop := Allowed (peak p c.1) (nxt (peak p c.1) c.2)

theorem mem_gaps (c : Cut) (xs : List Nat) : c ∈ gaps xs ↔ c.1 ++ c.2 = xs := by
  rcases c with ⟨l,r⟩
  induction xs generalizing l with
  | nil => simp [gaps]
  | cons x xs ih =>
    cases l with
    | nil => simp [gaps]
    | cons y ys =>
      constructor
      · intro he
        rcases List.mem_cons.mp he with h|h
        · simp at h
        obtain ⟨⟨u,v⟩,hm,eq⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq, List.cons.injEq] at eq
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
        exact congrArg (List.cons _) ((ih _).mp hm)
      · intro h
        simp only [List.cons_append, List.cons.injEq] at h
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨(ys,r),(ih ys).mpr h.2,by simp [h.1]⟩)

open Classical in
noncomputable def collect {α β : Type} (xs : List α) (ok : α → Prop) (f : α → β) : List β :=
  (xs.filter (fun a => decide (ok a))).map f

open Classical in
theorem collect_cons {α β : Type} (x : α) (xs : List α) (ok : α → Prop) (f : α → β) :
    collect (x::xs) ok f =
      (if ok x then [f x] else []) ++ collect xs ok f := by
  by_cases h : ok x <;> simp [collect, h]

@[simp] theorem collect_nil {α β : Type} (ok : α → Prop) (f : α → β) :
    collect [] ok f = [] := rfl

theorem collect_map {α β γ : Type} (xs : List α) (g : α → β) (ok : β → Prop) (f : β → γ) :
    collect (xs.map g) ok f = collect xs (fun a => ok (g a)) (fun a => f (g a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,collect_cons,ih]

theorem map_collect {α β γ : Type} (xs : List α) (ok : α → Prop) (f : α → β) (g : β → γ) :
    (collect xs ok f).map g = collect xs ok (fun a => g (f a)) := by
  simp [collect,Function.comp_def]

def raiseHead (s : State) : State := (s.1+1,s.2)
def pushHead (s : State) : State := (0, if s.1 = 0 then s.2 else s.1::s.2)

def back (p x : Nat) (t : Profile) : Profile :=
  if x < p then (x, pushHead t.2)
  else (t.1, if Allowed p t.1 then raiseHead t.2 else t.2)

def profile (p : Nat) : List Nat → Profile
  | [] => (0,1,[])
  | x::xs => back p x (profile (max p x) xs)

def state : List Nat → State
  | [] => (0,[])
  | x::xs => (profile x xs).2

theorem nxt_profile (p : Nat) (xs : List Nat) : (profile p xs).1 = nxt p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x < p
    · simp [profile,back,nxt,hx]
    · simp [profile,back,nxt,hx,Nat.max_eq_right (Nat.le_of_not_lt hx),ih]

theorem nxt_mem (p : Nat) (xs : List Nat) : nxt p xs = 0 ∨ nxt p xs ∈ xs := by
  induction xs generalizing p with
  | nil => simp [nxt]
  | cons x xs ih =>
    rw [nxt]
    split
    · exact Or.inr (by simp)
    · exact (ih x).imp_right (List.mem_cons_of_mem x)

theorem front_state {a : Nat} {xs : List Nat} (hs : Large a xs) :
    state (a::xs) = raiseHead (state xs) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hx := hs x (by simp)
    have op : Allowed a (profile x xs).1 := by
      rw [nxt_profile]
      exact (nxt_mem x xs).imp_right (fun h => hs _ (List.mem_cons_of_mem x h))
    simp [state,profile,back,Nat.max_eq_right (by omega : a ≤ x),show ¬x<a by omega,op]

/-- Insert before the next nonrecord, or update a later group. -/
def variants (a : Nat) (t : Profile) : List Profile :=
  (down t.2.1).map (fun r => (a,0,r::t.2.2)) ++
  (edits t.2.2).map (fun bs => (t.1,t.2.1,bs))

theorem variants_push (a x : Nat) (s : State) (y : Nat) :
    variants a (x,pushHead s) =
      (variants a (y,s)).map (fun t => (x,pushHead t.2)) := by
  rcases s with ⟨k,bs⟩
  cases k <;> simp [variants, pushHead, down, edits, List.map_map, Function.comp_def]

theorem variants_back {a p : Nat} (ha : 0 < a) (hp : a < p) (x : Nat) (hxpos : 0 < x) (t : Profile) :
    variants a (back p x t) =
      (if Allowed p (back p x t).1 then [(a,pushHead (back p x t).2)] else []) ++
        (variants a t).map (back p x) := by
  rcases t with ⟨y,s⟩
  by_cases hx : x < p
  · have no : ¬Allowed p x := by unfold Allowed; omega
    simp only [back,if_pos hx,no,if_false,List.nil_append]
    rw [show back p x = (fun t => (x,pushHead t.2)) by funext t; simp [back,hx]]
    exact variants_push a x s y
  · have no : ¬ Allowed p a := by unfold Allowed; omega
    by_cases op : Allowed p y
    · simp [back,hx,variants,op,no,raiseHead,pushHead,down,List.map_map,Function.comp_def]
    · simp [back,hx,variants,op,no,List.map_map,Function.comp_def]

noncomputable def actual (a p : Nat) (xs : List Nat) : List Profile :=
  collect (gaps xs) (openAt p) (fun c => profile p (insertAt a c))

theorem actual_step (a p x : Nat) (xs : List Nat) :
    actual a p (x::xs) =
      (if Allowed p (nxt p (x::xs)) then [profile p (a::x::xs)] else []) ++
      (actual a (max p x) xs).map (back p x) := by
  unfold actual
  rw [gaps,collect_cons,collect_map,map_collect]
  by_cases h : Allowed p (nxt p (x::xs)) <;>
    simp only [openAt, peak, insertAt, List.nil_append,List.cons_append,profile,h, if_true,if_false] <;>
    rfl

theorem actual_eq {a p : Nat} (ha : 0 < a) (hp : a < p)
    {xs : List Nat} (hs : Large a xs) :
    actual a p xs = variants a (profile p xs) := by
  induction xs generalizing p with
  | nil => simp [actual,gaps,collect_cons,openAt,peak,nxt,insertAt,
      profile,back,Allowed,hp,pushHead,variants,down,edits]
  | cons x xs ih =>
    have hx := hs x (by simp)
    rw [actual_step, ih (by omega) (fun y hy => hs y (List.mem_cons_of_mem x hy))]
    have eq : profile p (a::x::xs) = (a,pushHead (profile p (x::xs)).2) := by
      rw [profile,Nat.max_eq_left (by omega : a ≤ p)]
      simp [back,hp]
    rw [eq,← nxt_profile,profile,variants_back ha hp x (by omega) _]

theorem profile_moves {a : Nat} (ha : 0 < a)
    {xs : List Nat} (hs : Large a xs) :
    collect (gaps xs) (openAt 0) (fun c => state (insertAt a c)) = moves (state xs) := by
  have op : openAt 0 ([],xs) := by
    change Allowed 0 (nxt 0 xs)
    unfold Allowed
    omega
  cases xs with
  | nil => simp [gaps,collect_cons,op,moves,insertAt,state,profile,down,edits]
  | cons x xs =>
    rw [gaps,collect_cons, if_pos op,collect_map]
    have hx := hs x (by simp)
    have h := actual_eq ha hx (xs:=xs) (fun y hy => hs y (List.mem_cons_of_mem x hy))
    have eq := congrArg (List.map (fun t : Profile => t.2)) h
    rw [actual,map_collect] at eq
    have fr := front_state hs
    simp only [insertAt,List.nil_append,List.cons_append,openAt,peak,Nat.zero_max] at *
    rw [fr]
    simp only [state,List.cons.injEq,raiseHead,moves]
    simp only [variants,List.map_append,List.map_map,Function.comp_def] at eq
    exact ⟨True.intro,eq⟩

end Barred
