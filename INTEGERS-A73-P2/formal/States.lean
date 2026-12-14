import Address

/-! Link the transition table to the matrix rules for every nonroot point.
Index s : Fin 15 corresponds to row s+1 of the paper (the root is separate). -/
namespace PPQ

inductive Sign | neg | zero | pos
deriving DecidableEq, Repr

def sign (z : Int) : Sign := if z < 0 then .neg else if z = 0 then .zero else .pos

structure View where
  twin : Bool
  x0 : Bool
  y0 : Bool
  a : Sign
  b : Sign
  c : Sign
deriving DecidableEq, Repr

def view (p : Point) : View :=
  ⟨decide (p.x = p.y),decide (p.x = 0),decide (p.y = 0),
    sign (p.h-p.y-p.z),sign (p.h-p.x-p.z),sign (p.h-p.x-p.y)⟩

def accepts (s : View) (m : Mask) : Prop :=
  (m.x = true → s.x0 = false) ∧ (m.y = true → s.y0 = false) ∧
  (s.twin = true → m.y = true → m.x = true) ∧
  (m.x = false ∨ m.y = false ∨ m.z = false) ∧
  (m.y = true → m.z = true → s.a ≠ .neg) ∧
  (m.x = true → m.z = true → s.b ≠ .neg) ∧
  (m.x = true → m.y = true → s.c ≠ .neg)

instance (s : View) (m : Mask) : Decidable (accepts s m) := by
  unfold accepts
  infer_instance

def outSign (zero minus : Bool) : Sign :=
  if zero then .zero else if minus then .pos else .neg

def outView (s : View) (m : Mask) : View :=
  ⟨s.twin && (m.x == m.y),
   m.y && m.z && decide (s.a = .zero),
   m.x && m.z && decide (s.b = .zero),
   outSign s.x0 m.x,outSign s.y0 m.y,outSign false m.z⟩

private theorem not_neg (a : Int) : sign a ≠ .neg ↔ 0 ≤ a := by
  unfold sign
  split
  · simp; omega
  · split <;> simp <;> omega

private theorem is_zero (a : Int) : sign a = .zero ↔ a = 0 := by
  unfold sign
  split
  · simp; omega
  · split <;> simp_all

private theorem pair_test (h a b : Int) (u v : Bool)
    (na : 0 ≤ a) (nb : 0 ≤ b) (l : a < h) (r : b < h) :
    0 ≤ h+flipSign u a+flipSign v b ↔
      (u = true → v = true → sign (h-a-b) ≠ .neg) := by
  cases u <;> cases v <;> simp [not_neg,flipSign] <;> omega

private theorem pair_zero (h a b : Int) (u v : Bool)
    (na : 0 ≤ a) (nb : 0 ≤ b) (l : a < h) (r : b < h) :
    decide (h+flipSign u a+flipSign v b = 0) =
      (u && v && decide (sign (h-a-b) = .zero)) := by
  cases u <;> cases v <;> simp [is_zero,flipSign] <;> omega

private theorem expand_child (p : Point) (m : Mask) :
    (child p m).x = p.h+flipSign m.y p.y+flipSign m.z p.z ∧
    (child p m).y = p.h+flipSign m.x p.x+flipSign m.z p.z ∧
    (child p m).z = p.h+flipSign m.x p.x+flipSign m.y p.y := by
  simp only [child,F,signed]
  omega

theorem rules_agree {p : Point} (v : Vertex p) (n : p ≠ root) (m : Mask) :
    Rule p m ↔ accepts (view p) m := by
  obtain ⟨a,b,c,_⟩ := strict v n
  have z : 0 < p.z := by
    have f := v.parity.2.2.2
    have g := v.nn.2.2
    omega
  have e : NN (child p m) ↔
      (m.y = true → m.z = true → sign (p.h-p.y-p.z) ≠ .neg) ∧
      (m.x = true → m.z = true → sign (p.h-p.x-p.z) ≠ .neg) ∧
      (m.x = true → m.y = true → sign (p.h-p.x-p.y) ≠ .neg) := by
    obtain ⟨x,y,w⟩ := expand_child p m
    rw [NN,x,y,w,pair_test _ _ _ _ _ v.nn.2.1 v.nn.2.2 b c,
        pair_test _ _ _ _ _ v.nn.1 v.nn.2.2 a c,
        pair_test _ _ _ _ _ v.nn.1 v.nn.2.1 a b]
  simp only [accepts,view,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · intro r
    exact ⟨r.clean.1,r.clean.2.1,r.tie,r.seven,e.mp r.nn⟩
  · rintro ⟨x,y,t,sev,h⟩
    exact ⟨fun h => False.elim (n h),⟨x,y,fun _ => by omega⟩,t,sev,e.mpr h⟩

instance (p : Point) (m : Mask) : Decidable (Rule p m) := by
  let test := (p = root → m = noneM) ∧ Clean p m ∧
    (p.x = p.y → m.y = true → m.x = true) ∧
    (m.x = false ∨ m.y = false ∨ m.z = false) ∧ NN (child p m)
  have e : test ↔ Rule p m := by
    constructor
    · rintro ⟨a,b,c,d,f⟩
      exact ⟨a,b,c,d,f⟩
    · intro r
      exact ⟨r.initial,r.clean,r.tie,r.seven,r.nn⟩
  have : Decidable test := by unfold test Clean NN; infer_instance
  exact decidable_of_iff test e

private theorem sign_update (x : Int) (b : Bool) (e : 0 ≤ x) :
    sign (-flipSign b x) = outSign (decide (x = 0)) b := by
  by_cases z : x = 0
  · subst x
    cases b <;> decide
  have p : 0 < x := by omega
  have h : ¬ x < 0 := by omega
  cases b <;> simp [sign,outSign,flipSign,z,h,p]

private theorem signed_tie (p : Point) (m : Mask) (e : NN p) (c : Clean p m) :
    decide (flipSign m.x p.x = flipSign m.y p.y) =
      (decide (p.x = p.y) && (m.x == m.y)) := by
  obtain ⟨x,y,_⟩ := e
  rcases m with ⟨a,b,t⟩
  cases a <;> cases b <;> simp [Clean,flipSign] at c ⊢ <;> omega

theorem transition {p : Point} {m : Mask} (v : Vertex p) (n : p ≠ root)
    (r : Rule p m) : view (child p m) = outView (view p) m := by
  obtain ⟨a,b,c,_⟩ := strict v n
  obtain ⟨x,y,z⟩ := expand_child p m
  have t : decide ((child p m).x = (child p m).y) =
      (decide (p.x = p.y) && (m.x == m.y)) := by
    rw [←signed_tie p m v.nn r.clean]
    exact decide_eq_decide.mpr (by rw [x,y]; omega)
  have f : decide ((child p m).x = 0) =
      (m.y && m.z && decide (sign (p.h-p.y-p.z) = .zero)) := by
    rw [x]
    exact pair_zero _ _ _ _ _ v.nn.2.1 v.nn.2.2 b c
  have g : decide ((child p m).y = 0) =
      (m.x && m.z && decide (sign (p.h-p.x-p.z) = .zero)) := by
    rw [y]
    exact pair_zero _ _ _ _ _ v.nn.1 v.nn.2.2 a c
  have i : (child p m).h-(child p m).y-(child p m).z = -flipSign m.x p.x := by
    simp only [child,F,signed]; omega
  have j : (child p m).h-(child p m).x-(child p m).z = -flipSign m.y p.y := by
    simp only [child,F,signed]; omega
  have k : (child p m).h-(child p m).x-(child p m).y = -flipSign m.z p.z := by
    simp only [child,F,signed]; omega
  have u : decide (p.z = 0) = false := by
    have h := v.parity.2.2.2
    exact decide_eq_false (by omega)
  rw [view,t,f,g,i,j,k,sign_update p.x m.x v.nn.1,sign_update p.y m.y v.nn.2.1,
    sign_update p.z m.z v.nn.2.2,u]
  rfl

abbrev Index := Fin 15

def bit0 : Mask := ⟨false,false,false⟩
def bit2 : Mask := ⟨true,false,false⟩
def bit3 : Mask := ⟨false,true,false⟩
def bit4 : Mask := ⟨false,false,true⟩
def bit23 : Mask := ⟨true,true,false⟩
def bit24 : Mask := ⟨true,false,true⟩
def bit34 : Mask := ⟨false,true,true⟩

def alphabet : List Mask := [bit0,bit2,bit3,bit4,bit23,bit24,bit34]

def data (i : Index) : View := match i.val with
  | 0 => ⟨true,false,false,.zero,.zero,.neg⟩
  | 1 => ⟨true,false,false,.neg,.neg,.neg⟩
  | 2 => ⟨false,false,false,.pos,.neg,.neg⟩
  | 3 => ⟨true,false,false,.neg,.neg,.pos⟩
  | 4 => ⟨false,false,true,.pos,.neg,.pos⟩
  | 5 => ⟨false,false,false,.neg,.neg,.neg⟩
  | 6 => ⟨false,false,false,.neg,.pos,.neg⟩
  | 7 => ⟨false,false,false,.neg,.neg,.pos⟩
  | 8 => ⟨false,false,false,.neg,.pos,.pos⟩
  | 9 => ⟨true,false,false,.pos,.pos,.neg⟩
  | 10 => ⟨false,false,false,.neg,.zero,.neg⟩
  | 11 => ⟨false,false,false,.pos,.zero,.neg⟩
  | 12 => ⟨false,false,false,.neg,.zero,.pos⟩
  | 13 => ⟨false,false,false,.pos,.neg,.pos⟩
  | _ => ⟨false,false,false,.pos,.pos,.neg⟩

def row (i : Index) : List (Mask × Index) := match i.val with
  | 0 => [(bit0,1),(bit2,2),(bit4,3),(bit24,4)]
  | 1 => [(bit0,1),(bit2,2),(bit4,3)]
  | 2 => [(bit0,5),(bit2,2),(bit3,6),(bit4,7),(bit34,8)]
  | 3 => [(bit0,1),(bit2,2),(bit4,3),(bit23,9)]
  | 4 => [(bit0,10),(bit2,11),(bit4,12)]
  | 5 => [(bit0,5),(bit2,2),(bit3,6),(bit4,7)]
  | 6 => [(bit0,5),(bit2,2),(bit3,6),(bit4,7),(bit24,13)]
  | 7 => [(bit0,5),(bit2,2),(bit3,6),(bit4,7),(bit23,14)]
  | 8 => [(bit0,5),(bit2,2),(bit3,6),(bit4,7),(bit23,14),(bit24,13)]
  | 9 => [(bit0,1),(bit2,2),(bit4,3),(bit24,13)]
  | 10 => [(bit0,5),(bit2,2),(bit3,6),(bit4,7),(bit24,4)]
  | 11 => [(bit0,5),(bit2,2),(bit3,6),(bit4,7),(bit24,4),(bit34,8)]
  | 12 => [(bit0,5),(bit2,2),(bit3,6),(bit4,7),(bit23,14),(bit24,4)]
  | 13 => [(bit0,5),(bit2,2),(bit3,6),(bit4,7),(bit23,14),(bit34,8)]
  | _ => [(bit0,5),(bit2,2),(bit3,6),(bit4,7),(bit24,13),(bit34,8)]

theorem all_masks (m : Mask) :
    m ∈ alphabet ↔ m.x = false ∨ m.y = false ∨ m.z = false := by
  rcases m with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide

theorem no_repeat : alphabet.Nodup := by decide

theorem table : ∀ i : Index,
    alphabet.filter (fun m => decide (accepts (data i) m)) = (row i).map Prod.fst ∧
      (row i).all (fun t => decide (outView (data i) t.1 = data t.2)) = true := by
  decide

def branches (p : Point) : List Mask := alphabet.filter (fun m => decide (Rule p m))

theorem usable {p : Point} {m : Mask} : m ∈ branches p ↔ Rule p m := by
  simp only [branches,List.mem_filter,decide_eq_true_eq,all_masks]
  exact ⟨fun h => h.2,fun h => ⟨h.seven,h⟩⟩

theorem usable_row {p : Point} {i : Index} (v : Vertex p) (n : p ≠ root)
    (e : view p = data i) : branches p = (row i).map Prod.fst := by
  rw [←(table i).1,←e,branches]
  have same : (fun m => decide (Rule p m)) = (fun m => decide (accepts (view p) m)) := by
    funext m
    exact decide_eq_decide.mpr (rules_agree v n m)
  rw [same]

theorem move {p : Point} {i : Index} (v : Vertex p) (n : p ≠ root)
    (e : view p = data i) {t : Mask × Index} (a : t ∈ row i) :
    Rule p t.1 ∧ Vertex (child p t.1) ∧ child p t.1 ≠ root ∧
    view (child p t.1) = data t.2 := by
  have r : Rule p t.1 := by
    rw [←usable,usable_row v n e]
    exact List.mem_map.mpr ⟨t,a,rfl⟩
  have s := List.all_eq_true.mp (table i).2 t a
  rw [decide_eq_true_eq] at s
  exact ⟨r,child_ok v r,(parse v r).2.2.1,by rw [transition v n r,e,s]⟩

def top := child root bit0

theorem first_step : branches root = [bit0] ∧ Rule root bit0 ∧
    top ≠ root ∧ view top = data 0 := by decide

#print axioms rules_agree
#print axioms transition
#print axioms table
#print axioms move
end PPQ
