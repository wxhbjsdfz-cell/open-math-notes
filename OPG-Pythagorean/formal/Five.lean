import Init

/-!
A four-test descent for primitive Pythagorean quintuples.
The four spatial coordinates are in decreasing order, with ties allowed.
In mode true they must be positive. In mode false zero is permitted.
-/
namespace Five

structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  t : Int
deriving DecidableEq, Repr

def Q (x : V) : Int :=
  x.a*x.a + x.b*x.b + x.c*x.c + x.d*x.d - x.t*x.t

def Divides (k : Int) (x : V) : Prop :=
  k ∣ x.a ∧ k ∣ x.b ∧ k ∣ x.c ∧ k ∣ x.d ∧ k ∣ x.t

def Primitive (x : V) : Prop := ∀ k, Divides k x → k ∣ (1 : Int)

def Sorted (x : V) : Prop := x.b ≤ x.a ∧ x.c ≤ x.b ∧ x.d ≤ x.c

structure Vertex (pos : Bool) (x : V) : Prop where
  cone : Q x = 0
  prim : Primitive x
  order : Sorted x
  nonneg : 0 ≤ x.d
  positive : pos = true → 0 < x.d
  time : 0 < x.t

def root (pos : Bool) : V :=
  if pos then ⟨1,1,1,1,2⟩ else ⟨1,0,0,0,1⟩

/-- Mix three signed legs and time, retaining the fourth leg. -/
def mix (x : V) : V :=
  ⟨x.t-x.b-x.c, x.t-x.a-x.c, x.t-x.a-x.b, x.d,
   2*x.t-x.a-x.b-x.c⟩

theorem mix_involution (x : V) : mix (mix x) = x := by
  cases x
  simp [mix]
  omega

theorem mix_Q (x : V) : Q (mix x) = Q x := by
  simp only [Q, mix]
  grind

theorem mix_dvd {k : Int} {x : V} (h : Divides k x) : Divides k (mix x) := by
  obtain ⟨a,b,c,d,t⟩ := h
  exact ⟨Int.dvd_sub (Int.dvd_sub t b) c, Int.dvd_sub (Int.dvd_sub t a) c,
    Int.dvd_sub (Int.dvd_sub t a) b, d,
    Int.dvd_sub (Int.dvd_sub (Int.dvd_sub (Int.dvd_mul_of_dvd_right t) a) b) c⟩

theorem mix_prim {x : V} (h : Primitive x) : Primitive (mix x) := by
  intro k div
  have twice := mix_dvd div
  rw [mix_involution] at twice
  exact h k twice

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hh := Int.mul_nonneg hn hn
    grind

private theorem sq_strict {x : Int} (h : x ≠ 0) : 0 < x*x := by
  have hp := sq x
  have hn : x*x ≠ 0 := fun he => (Int.mul_eq_zero.mp he).elim h h
  omega

theorem mix_time {x : V} (h : Q x = 0) (t : 0 < x.t) : 0 < (mix x).t := by
  have p := sq (x.a-x.b)
  have q := sq (x.a-x.c)
  have r := sq (x.b-x.c)
  have u := sq x.d
  have v := Int.mul_pos t t
  by_cases hsum : x.a+x.b+x.c < 2*x.t
  · simp only [mix]
    omega
  have hle : 2*x.t ≤ x.a+x.b+x.c := by omega
  have w := Int.mul_le_mul hle hle (by omega) (by omega)
  unfold Q at h
  grind


def Good (pos : Bool) (x : V) : Prop :=
  x.t > 0 ∧ Q x = 0 ∧ Primitive x ∧
  (pos = true → x.a ≠ 0 ∧ x.b ≠ 0 ∧ x.c ≠ 0 ∧ x.d ≠ 0)

def Guard (pos : Bool) (x : V) : Prop :=
  x.t < x.a + x.b + x.c ∧
  (pos = true → x.t ≠ x.a+x.b ∧ x.t ≠ x.a+x.c ∧ x.t ≠ x.b+x.c)

instance (pos : Bool) (x : V) : Decidable (Guard pos x) := by
  unfold Guard
  infer_instance

theorem mix_step {pos : Bool} {x : V} (g : Good pos x) (h : Guard pos x) :
    Good pos (mix x) ∧ (mix x).t < x.t := by
  obtain ⟨ht, hq, hp, hn⟩ := g
  obtain ⟨lt, ne⟩ := h
  refine ⟨⟨mix_time hq ht, (mix_Q x).trans hq, mix_prim hp, ?_⟩, ?_⟩
  · intro p
    have e := ne p
    have d := hn p
    simp only [mix]
    omega
  · simp only [mix]
    omega

def testB (x : V) : V := ⟨x.a,x.b,x.d,x.c,x.t⟩
def testC (x : V) : V := ⟨x.a,x.b,-x.d,x.c,x.t⟩
def testD (x : V) : V := ⟨x.b,x.c,x.d,x.a,x.t⟩

def pick (pos : Bool) (x : V) : V :=
  if Guard pos x then x else
  if Guard pos (testB x) then testB x else
  if Guard pos (testC x) then testC x else testD x

theorem pick_ok {pos : Bool} {x : V} (g : Good pos x) :
    Good pos (pick pos x) ∧ (pick pos x).t = x.t := by
  have qb : Q (testB x) = Q x := by simp only [Q, testB]; grind
  have qc : Q (testC x) = Q x := by simp only [Q, testC]; grind
  have qd : Q (testD x) = Q x := by simp only [Q, testD]; grind
  unfold pick
  obtain ⟨a,b,c,d⟩ := g
  split
  · exact ⟨⟨a,b,c,d⟩, rfl⟩
  split
  · refine ⟨⟨a, qb.trans b, ?_, ?_⟩, rfl⟩
    · rintro k ⟨i,j,l,m,t⟩
      exact c k ⟨i,j,m,l,t⟩
    · intro p
      obtain ⟨i,j,l,m⟩ := d p
      exact ⟨i,j,m,l⟩
  split
  · refine ⟨⟨a, qc.trans b, ?_, ?_⟩, rfl⟩
    · rintro k ⟨i,j,l,m,t⟩
      exact c k ⟨i,j,m,Int.dvd_neg.mp l,t⟩
    · intro p
      obtain ⟨i,j,l,m⟩ := d p
      refine ⟨i,j,?_,l⟩
      simp only [testC]
      omega
  · refine ⟨⟨a, qd.trans b, ?_, ?_⟩, rfl⟩
    · rintro k ⟨i,j,l,m,t⟩
      exact c k ⟨m,i,j,l,t⟩
    · intro p
      obtain ⟨i,j,l,m⟩ := d p
      exact ⟨j,l,m,i⟩

private theorem posunit (z : Int) (hp : 0 < z) (h : z ∣ 1) : z = 1 := by
  have hle := Int.le_of_dvd (show (0 : Int) < 1 by decide) h
  omega

private theorem nonaxis {pos : Bool} {x : V} (v : Vertex pos x) (h : x ≠ root pos) :
    0 < x.b := by
  obtain ⟨q, prim, ⟨ab,bc,cd⟩, hn, hp, t⟩ := v
  by_cases hb : 0 < x.b
  · exact hb
  have b : x.b = 0 := by omega
  have c : x.c = 0 := by omega
  have d : x.d = 0 := by omega
  have eq : x.a = x.t := by
    have f : (x.a-x.t)*(x.a+x.t) = 0 := by
      unfold Q at q
      grind
    have := Int.mul_eq_zero.mp f
    omega
  have u := posunit x.t t (prim x.t (by
    simp [Divides,eq,b,c,d]))
  have e : pos = false := by cases pos <;> simp_all
  exfalso
  apply h
  cases x
  simp_all [root]

private theorem first_sum {pos : Bool} {x : V} (v : Vertex pos x) (h : x ≠ root pos) :
    x.t < x.a+x.b+x.c ∧ x.t < x.a+x.b+x.d := by
  have pb := nonaxis v h
  obtain ⟨q, _, ⟨ab,bc,cd⟩, hn, _, t⟩ := v
  unfold Q at q
  have h1 := Int.mul_pos (show 0 < x.a by omega) pb
  have h2 := Int.mul_le_mul (show x.c ≤ x.a by omega) bc (by omega) (by omega)
  have h3 := Int.mul_le_mul cd cd hn (by omega)
  have h4 := Int.mul_nonneg (show 0 ≤ x.a by omega) hn
  have h5 := Int.mul_nonneg (show 0 ≤ x.b by omega) hn
  have H : x.t < x.a+x.b+x.d := by
    by_cases hl : x.a+x.b+x.d ≤ x.t
    · have h6 := Int.mul_le_mul hl hl (by omega) (by omega)
      grind
    · omega
  omega

private theorem not_top_pair {x : V} (v : Vertex true x) (h : x ≠ root true) :
    x.t ≠ x.a+x.b := by
  intro eq
  obtain ⟨q, prim, ⟨ab,bc,cd⟩, _, hp, _⟩ := v
  have pd := hp rfl
  have pb : 0 < x.b := by omega
  have pc : 0 < x.c := by omega
  unfold Q at q
  have lt {a b : Int} (pa : 0 < a) (l : a < b) : a*a < b*b :=
    Int.mul_lt_mul l (by omega) pa (by omega)
  have e : 2*(x.a*x.b) = x.c*x.c + x.d*x.d := by grind
  have h1 := Int.mul_le_mul_of_nonneg_right ab (show 0 ≤ x.b by omega)
  have h2 := Int.mul_le_mul bc bc (by omega) (by omega)
  have h3 := Int.mul_le_mul cd cd (by omega) (by omega)
  have h4 : x.b = x.a := by
    by_cases l : x.b < x.a
    · have := Int.mul_lt_mul_of_pos_right l pb
      omega
    · omega
  have h5 : x.c = x.b := by
    by_cases l : x.c < x.b
    · have := lt pc l
      omega
    · omega
  have h6 : x.d = x.c := by
    by_cases l : x.d < x.c
    · have := lt pd l
      omega
    · omega
  have u := posunit x.a (by omega) (prim x.a (by
    simp [Divides,eq,h4,h5,h6]
    exact Int.dvd_add (Int.dvd_refl _) (Int.dvd_refl _)))
  apply h
  cases x
  simp_all [root]

private theorem tied {x : V} (v : Vertex true x) (h : x ≠ root true)
    (e1 : x.t = x.a+x.c ∨ x.t = x.b+x.c)
    (e2 : x.t = x.a+x.d ∨ x.t = x.b+x.d) :
    x.c = x.d ∧ x.t = x.a+x.c ∧ x.a > x.b := by
  have ne := not_top_pair v h
  obtain ⟨q, _, ⟨ab,_,cd⟩, _, hp, _⟩ := v
  have pd := hp rfl
  unfold Q at q
  have common : x.c = x.d := by
    by_cases eq : x.c = x.d
    · exact eq
    have ha : x.t = x.a+x.d := by omega
    have hb : x.t = x.b+x.c := by omega
    have s1 := sq (x.b-x.d)
    have s2 := sq_strict (show x.c-x.d ≠ 0 by omega)
    have rel : x.a = x.b+x.c-x.d := by omega
    rw [hb,rel] at q
    have sum : (x.b-x.d)*(x.b-x.d) + (x.c-x.d)*(x.c-x.d) = 0 := by grind
    omega
  have diff : x.t ≠ x.b+x.c := by
    intro e
    have n : x.a ≠ x.c := by omega
    have s1 := sq_strict (show x.a-x.c ≠ 0 by omega)
    have s2 := Int.mul_le_mul_of_nonneg_right ab (show 0 ≤ x.c by omega)
    rw [e, ←common] at q
    have sum : (x.a-x.c)*(x.a-x.c) + 2*(x.a*x.c) = 2*(x.b*x.c) := by grind
    omega
  exact ⟨common, by omega, by omega⟩

private theorem last_guard {x : V} (v : Vertex true x) (h : x ≠ root true)
    (f : ¬ Guard true x) (g : ¬ Guard true (testB x))
    (j : ¬ Guard true (testC x)) : Guard true (testD x) := by
  have top := not_top_pair v h
  have sums := first_sum v h
  simp only [Guard, testB, testC, testD, true_implies] at f g j ⊢
  have e1 : x.t = x.a+x.c ∨ x.t = x.b+x.c := by omega
  have e2 : x.t = x.a+x.d ∨ x.t = x.b+x.d := by omega
  obtain ⟨cd,eq,ab⟩ := tied v h e1 e2
  have hp := v.positive rfl
  have low := v.order.2.1
  have small : x.b ≤ 2*x.c := by omega
  have hq := v.cone
  unfold Q at hq
  have lt : x.a < x.b+x.c := by
    by_cases ha : x.b+x.c ≤ x.a
    · have h1 := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ x.c by omega)
      have h2 := Int.mul_le_mul_of_nonneg_right small (show 0 ≤ x.b by omega)
      have h3 := Int.mul_pos hp hp
      rw [eq, ←cd] at hq
      rw [←cd] at h3
      have sum : x.b*x.b + x.c*x.c = 2*(x.a*x.c) := by grind
      have aux : (x.b+x.c)*x.c = x.b*x.c+x.c*x.c := by grind
      have aux2 : 2*x.c*x.b = 2*(x.b*x.c) := by grind
      omega
    · omega
  omega

theorem pick_guard {pos : Bool} {x : V} (v : Vertex pos x) (h : x ≠ root pos) :
    Guard pos (pick pos x) := by
  unfold pick
  split
  · assumption
  split
  · assumption
  split
  · assumption
  cases pos
  · have hf : Guard false x := ⟨(first_sum v h).1, by simp⟩
    contradiction
  · exact last_guard v h (by assumption) (by assumption) (by assumption)


/-- Absolute values followed by a comparison network on four wires. -/
def mag (x : Int) := if x < 0 then -x else x
def mags (x : V) : V := ⟨mag x.a, mag x.b, mag x.c, mag x.d, x.t⟩
def twin (x : V) : V :=
  ⟨max x.a x.b, min x.a x.b, max x.c x.d, min x.c x.d, x.t⟩
def outer (x : V) : V :=
  ⟨max x.a x.c, max x.b x.d, min x.a x.c, min x.b x.d, x.t⟩
def inner (x : V) : V :=
  ⟨x.a, max x.b x.c, min x.b x.c, x.d, x.t⟩
def sort (x : V) : V := inner (outer (twin x))
def canonical (x : V) : V := sort (mags x)
def All (P : Int → Prop) (x : V) : Prop := P x.a ∧ P x.b ∧ P x.c ∧ P x.d

private theorem pair_all (P : Int → Prop) (a b : Int) :
    (P (max a b) ∧ P (min a b)) ↔ P a ∧ P b := by
  by_cases h : a ≤ b
  · rw [Int.max_eq_right h, Int.min_eq_left h, and_comm]
  · have f : b ≤ a := by omega
    rw [Int.max_eq_left f, Int.min_eq_right f]

theorem sort_all (P : Int → Prop) (x : V) : All P (sort x) ↔ All P x := by
  have h1 (z : V) : All P (twin z) ↔ All P z := by
    have := pair_all P z.a z.b
    have := pair_all P z.c z.d
    simp only [All,twin]
    grind
  have h2 (z : V) : All P (outer z) ↔ All P z := by
    have := pair_all P z.a z.c
    have := pair_all P z.b z.d
    simp only [All,outer]
    grind
  have h3 (z : V) : All P (inner z) ↔ All P z := by
    have := pair_all P z.b z.c
    simp only [All,inner]
    grind
  rw [sort,h3,h2,h1]

private theorem pair_sq (a b : Int) :
    max a b * max a b + min a b * min a b = a*a+b*b := by
  by_cases h : a ≤ b
  · rw [Int.max_eq_right h, Int.min_eq_left h, Int.add_comm]
  · have f : b ≤ a := by omega
    rw [Int.max_eq_left f, Int.min_eq_right f]

theorem canonical_Q (x : V) : Q (canonical x) = Q x := by
  have h1 (z : V) : Q (twin z) = Q z := by
    have := pair_sq z.a z.b
    have := pair_sq z.c z.d
    simp only [Q,twin]
    omega
  have h2 (z : V) : Q (outer z) = Q z := by
    have := pair_sq z.a z.c
    have := pair_sq z.b z.d
    simp only [Q,outer]
    omega
  have h3 (z : V) : Q (inner z) = Q z := by
    have := pair_sq z.b z.c
    simp only [Q,inner]
    omega
  have mh (a : Int) : mag a * mag a = a*a := by
    unfold mag
    split <;> grind
  rw [canonical,sort,h3,h2,h1]
  simp only [Q,mags,mh]

theorem canonical_prim {x : V} (h : Primitive x) : Primitive (canonical x) := by
  intro k div
  have l : All (fun z => k ∣ z) (sort (mags x)) :=
    ⟨div.1, div.2.1, div.2.2.1, div.2.2.2.1⟩
  have d := (sort_all _ _).mp l
  have dvd (a : Int) (h : k ∣ mag a) : k ∣ a := by
    unfold mag at h
    split at h
    · exact Int.dvd_neg.mp h
    · exact h
  exact h k ⟨dvd _ d.1, dvd _ d.2.1, dvd _ d.2.2.1, dvd _ d.2.2.2, div.2.2.2.2⟩

theorem canonical_good {pos : Bool} {x : V} (g : Good pos x) :
    Vertex pos (canonical x) := by
  obtain ⟨ht,q,p,nz⟩ := g
  refine ⟨(canonical_Q _).trans q, canonical_prim p, ?_, ?_, ?_, ht⟩
  · simp only [Sorted,canonical,sort,inner,outer,twin]
    omega
  · have hn (z) : 0 ≤ mag z := by unfold mag; split <;> omega
    exact ((sort_all (fun z => 0 ≤ z) (mags x)).mpr
      ⟨hn _,hn _,hn _,hn _⟩).2.2.2
  · intro eq
    have hp (z) (h : z ≠ 0) : 0 < mag z := by unfold mag; split <;> omega
    obtain ⟨a,b,c,d⟩ := nz eq
    exact ((sort_all (fun z => 0 < z) (mags x)).mpr
      ⟨hp _ a,hp _ b,hp _ c,hp _ d⟩).2.2.2

/-- The parent is consulted only away from the root. -/
def parent (pos : Bool) (x : V) := canonical (mix (pick pos x))

theorem descent {pos : Bool} {x : V} (v : Vertex pos x) (h : x ≠ root pos) :
    Vertex pos (parent pos x) ∧ (parent pos x).t < x.t := by
  have g : Good pos x := by
    refine ⟨v.time, v.cone, v.prim, ?_⟩
    intro e
    have := v.positive e
    have ord := v.order
    unfold Sorted at ord
    omega
  obtain ⟨gp,et⟩ := pick_ok g
  obtain ⟨gm,lt⟩ := mix_step gp (pick_guard v h)
  rw [et] at lt
  exact ⟨canonical_good gm, lt⟩


theorem root_vertex (pos : Bool) : Vertex pos (root pos) := by
  cases pos
  · refine ⟨by decide, ?_, by unfold Sorted; decide, by decide, by simp, by decide⟩
    intro k h
    exact h.1
  · refine ⟨by decide, ?_, by unfold Sorted; decide, by decide, fun _ => by decide, by decide⟩
    intro k h
    exact h.1

/-- Paths are read backwards from a vertex to the root, including both. -/
inductive Path (pos : Bool) : V → List V → Prop
  | stop : Path pos (root pos) [root pos]
  | step {x : V} {tail : List V} : Vertex pos x → x ≠ root pos →
      Path pos (parent pos x) tail → Path pos x (x :: tail)

theorem reaches {pos : Bool} {x : V} (v : Vertex pos x) :
    ∃ L, Path pos x L := by
  by_cases e : x = root pos
  · subst x
    exact ⟨_, .stop⟩
  · have step := descent v e
    obtain ⟨L, hl⟩ := reaches step.1
    exact ⟨x :: L, .step v e hl⟩
termination_by x.t.toNat
decreasing_by
  have hp := v.time
  have := step.2
  omega

theorem unique {pos : Bool} {x : V} {L K : List V} (a : Path pos x L) (b : Path pos x K) :
    K = L := by
  induction a generalizing K with
  | stop =>
    cases b with
    | stop => rfl
    | step _ ne _ => exact False.elim (ne rfl)
  | step _ ne _ ih =>
    cases b with
    | stop => exact False.elim (ne rfl)
    | step _ _ prev => rw [ih prev]

theorem path_bound {pos : Bool} {x : V} {L : List V} (p : Path pos x L) :
    L.Nodup ∧ ∀ z ∈ L, Vertex pos z ∧ z.t ≤ x.t := by
  induction p with
  | stop => simp [root_vertex]
  | @step x tail v h _ ih =>
    have lt := (descent v h).2
    obtain ⟨nd, bounds⟩ := ih
    constructor
    · have miss : x ∉ tail := by
        intro he
        have := (bounds x he).2
        omega
      exact List.nodup_cons.mpr ⟨miss,nd⟩
    · intro z hz
      rcases List.mem_cons.mp hz with e|inside
      · subst z
        exact ⟨v, by omega⟩
      · obtain ⟨vz,hz⟩ := bounds z inside
        exact ⟨vz, by omega⟩

/-- Both conventions. Each valid vertex has one simple path to the root. -/
theorem quintuple_tree {pos : Bool} {x : V} (v : Vertex pos x) :
    ∃ L, Path pos x L ∧ L.Nodup ∧ (∀ z ∈ L, Vertex pos z) ∧
      ∀ K, Path pos x K → K = L := by
  obtain ⟨L, h⟩ := reaches v
  obtain ⟨nd, bounds⟩ := path_bound h
  exact ⟨L,h,nd,(fun z m => (bounds z m).1),fun _ => unique h⟩

#print axioms mix_involution
#print axioms root_vertex
#print axioms descent
#print axioms quintuple_tree
end Five
