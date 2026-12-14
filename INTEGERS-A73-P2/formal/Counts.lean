import States

/-! Exact suffix counts and level sizes. No matrix recurrence is assumed. -/
namespace PPQ

/-- Forward words, unlike the reverse storage of the locator. -/
def words : Nat → Point → List (List Mask)
  | 0, _ => [[]]
  | n+1, p => (branches p).flatMap fun m => (words n (child p m)).map (List.cons m)

theorem distinct (n : Nat) (p : Point) : (words n p).Nodup := by
  induction n generalizing p with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro m _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h k => h (List.cons.inj k).2) (ih (child p m))
    · have t : (branches p).Nodup := List.Pairwise.filter _ no_repeat
      apply List.Pairwise.imp _ t
      intro a b h x rx y ry
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp rx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ry
      exact fun e => h (List.cons.inj e).1

inductive Runs : Point → List Mask → Point → Prop
  | stop (p : Point) : Runs p [] p
  | more {p : Point} {m : Mask} {w : List Mask} {q : Point} :
      Rule p m → Runs (child p m) w q → Runs p (m::w) q

theorem listed {p : Point} {n : Nat} {w : List Mask} :
    w ∈ words n p ↔ w.length = n ∧ ∃ q, Runs p w q := by
  induction n generalizing p w with
  | zero =>
    simp only [words,List.mem_singleton,List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨rfl,_,Runs.stop _⟩
    · exact And.left
  | succ n ih =>
    simp only [words,List.mem_flatMap,List.mem_map,usable]
    constructor
    · rintro ⟨m,r,w',l,rfl⟩
      obtain ⟨h,q,r'⟩ := ih.mp l
      exact ⟨by simp [h], q, Runs.more r r'⟩
    · rintro ⟨e,q,a⟩
      cases a with
      | stop => simp at e
      | more r rest =>
        exact ⟨_,r,_,ih.mpr ⟨by simpa using e,_,rest⟩,rfl⟩

theorem attach {p q : Point} {w hist : List Mask} (a : Runs p w q) (b : Path p hist) :
    Path q (w.reverse ++ hist) := by
  induction a generalizing hist with
  | stop => simpa
  | more r _ ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (Path.step b r)

theorem extend {p q : Point} {w : List Mask} {m : Mask}
    (a : Runs p w q) (r : Rule q m) : Runs p (w++[m]) (child q m) := by
  induction a with
  | stop => exact Runs.more r (Runs.stop _)
  | more u _ ih => exact Runs.more u (ih r)

theorem paths_at_root {w : List Mask} {n : Nat} :
    w ∈ words n root ↔ w.length = n ∧ ∃ p, Path p w.reverse := by
  rw [listed]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨q,a⟩
    exact ⟨q,by simpa using attach a Path.start⟩
  · rintro ⟨q,a⟩
    have rev {p u} (b : Path p u) : Runs root u.reverse p := by
      induction b with
      | start => exact Runs.stop _
      | step _ r ih =>
        rw [List.reverse_cons]
        exact extend ih r
    exact ⟨q,by simpa using rev a⟩

def count (n : Nat) (p : Point) : Int := (words n p).length
def A (f : Index → Int) (i : Index) : Int := ((row i).map (fun t => f t.2)).sum

private theorem as_int (l : List Nat) : (l.sum : Int) = (l.map Int.ofNat).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons,List.map_cons,List.sum_cons,Int.natCast_add,ih]
    rfl

theorem use_table {p : Point} {i : Index} {n : Nat} {f : Index → Int}
    (v : Vertex p) (ne : p ≠ root) (e : view p = data i)
    (ih : ∀ (q : Point) (j : Index), Vertex q → q ≠ root → view q = data j →
        2*count n q = f j) :
    2*count (n+1) p = A f i := by
  have scale (l : List Int) : 2*l.sum = (l.map (fun a => 2*a)).sum := by
    induction l with
    | nil => rfl
    | cons x xs h =>
      rw [List.sum_cons,List.map_cons,List.sum_cons,Int.mul_add,h]
  rw [count,words,List.length_flatMap,usable_row v ne e,as_int,scale,A]
  simp only [List.map_map,List.length_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t h
  obtain ⟨_,w,u,b⟩ := move v ne e h
  exact ih _ _ w u b

/-- Six functions on states suffice to count all descendant words. -/
def T (i : Index) : Int := if (data i).twin then 1 else 0
def B (i : Index) : Int := if (data i).twin && decide (bit23 ∈ (row i).map Prod.fst)
  then 1 else 0
def E (i : Index) : Int := if (data i).y0 then 1 else 0
def C (i : Index) : Int := if (data i).b = .zero then 1 else 0
def W (i : Index) : Int := 2-T i-E i
def D (i : Index) : Int := A W i - 5*W i

set_option maxRecDepth 4096 in
theorem identities : ∀ i : Index,
    A W i = 5*W i+D i ∧ A D i = D i ∧ A T i = 2*T i+B i ∧ A B i = T i ∧
    A E i = C i ∧ A C i = 3*E i := by decide

def pell : Nat → Int
  | 0 => 0
  | 1 => 1
  | n+2 => 2*pell (n+1)+pell n

def even3 : Nat → Int
  | 0 => 1
  | 1 => 0
  | n+2 => 3*even3 n

def odd3 : Nat → Int
  | 0 => 0
  | n+1 => even3 n

theorem powers3 (j : Nat) :
    even3 (2*j) = 3^j ∧ even3 (2*j+1) = 0 ∧
    odd3 (2*j) = 0 ∧ odd3 (2*j+1) = 3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨a,b,_,_⟩ := ih
    rw [show 2*(j+1) = 2*j+2 by omega]
    have u : even3 (2*j+2) = 3^(j+1) := by
      rw [even3,a,Int.pow_succ,Int.mul_comm]
    have v : even3 (2*j+2+1) = 0 := by
      rw [show 2*j+2+1 = 2*j+1+2 by omega,even3,b]
      rfl
    exact ⟨u,v,b,u⟩

def geom : Nat → Int
  | 0 => 0
  | n+1 => 5^n+geom n

theorem geom_closed (n : Nat) : 4*geom n = 5^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [geom,Int.pow_succ]
    omega

def combine (a b c d e f : Int) (i : Index) : Int :=
  a*W i + b*D i + c*T i + d*B i + e*E i + f*C i

theorem linear (a b c d e f : Int) (i : Index) :
    A (combine a b c d e f) i =
      a*A W i + b*A D i + c*A T i + d*A B i + e*A E i + f*A C i := by
  unfold A
  generalize row i = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,combine]
    grind

def formula (n : Nat) := combine (5^n) (geom n) (pell (n+1)) (pell n) (even3 n) (odd3 n)

theorem evolves (n : Nat) (i : Index) : A (formula n) i = formula (n+1) i := by
  have h : even3 (n+1) = 3*odd3 n := by
    cases n with
    | zero => rfl
    | succ n => rw [even3,odd3]
  obtain ⟨w,d,t,b,e,c⟩ := identities i
  unfold formula
  rw [linear,w,d,t,b,e,c,combine,Int.pow_succ,geom,pell,odd3,h]
  grind

theorem suffix_count (n : Nat) (p : Point) (i : Index) (v : Vertex p)
    (ne : p ≠ root) (e : view p = data i) : 2*count n p = formula n i := by
  induction n generalizing i p with
  | zero => simp [count,words,formula,combine,W,geom,pell,even3,odd3]; omega
  | succ n ih => exact (use_table v ne e ih).trans (evolves n i)

/-- Width of level n+1. odd3 n is zero for even n, and 3^(n/2) for odd n. -/
theorem width (n : Nat) :
    2*count (n+1) root = 5^n + pell (n+1) + odd3 n := by
  obtain ⟨a,b,c,e⟩ := first_step
  have h : count (n+1) root = count n top := by
    simp [count,words,a,top]
  rw [h,suffix_count n top 0 (child_ok root_vertex b) c e,formula,combine]
  rw [show W 0 = 1 by decide,show D 0 = 0 by decide,show T 0 = 1 by decide,
      show B 0 = 0 by decide,show E 0 = 0 by decide,show C 0 = 1 by decide]
  simp

#print axioms distinct
#print axioms paths_at_root
#print axioms identities
#print axioms suffix_count
#print axioms width
end PPQ
