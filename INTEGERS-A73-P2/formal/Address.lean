import Init

/-! A locator for the tree of primitive Pythagorean quadruples of
Rushall, Guttierez and McCarty. The input is in absolute values with
the odd leg last. The returned list stores the last edge FIRST. -/
namespace PPQ

structure Point where
  h : Int
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

structure Mask where
  x : Bool
  y : Bool
  z : Bool
deriving DecidableEq, Repr

def root : Point := ⟨1,0,0,1⟩
def noneM : Mask := ⟨false,false,false⟩
def norm (p : Point) := p.h*p.h - p.x*p.x - p.y*p.y - p.z*p.z
def divides (k : Int) (p : Point) := k ∣ p.h ∧ k ∣ p.x ∧ k ∣ p.y ∧ k ∣ p.z
def Primitive (p : Point) := ∀ k, divides k p → k ∣ 1
def NN (p : Point) := 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z
def Parity (p : Point) :=
  p.h % 2 = 1 ∧ p.x % 2 = 0 ∧ p.y % 2 = 0 ∧ p.z % 2 = 1

structure Vertex (p : Point) : Prop where
  pos : 0 < p.h
  nn : NN p
  cone : norm p = 0
  prim : Primitive p
  parity : Parity p

def sw (p : Point) : Point := ⟨p.h,p.y,p.x,p.z⟩
def Same (p q : Point) : Prop := p = q ∨ p = sw q
def mag (x : Int) := if x < 0 then -x else x
def unsigned (p : Point) : Point := ⟨p.h,mag p.x,mag p.y,mag p.z⟩
def flag (p : Point) : Mask := ⟨decide (p.x < 0),decide (p.y < 0),decide (p.z < 0)⟩
def flipSign (b : Bool) (x : Int) := if b then -x else x
def signed (p : Point) (m : Mask) : Point :=
  ⟨p.h,flipSign m.x p.x,flipSign m.y p.y,flipSign m.z p.z⟩

def F (p : Point) : Point :=
  let t := p.h+p.x+p.y+p.z
  ⟨p.h+t,t-p.x,t-p.y,t-p.z⟩
def delta (p : Point) : Int := p.x+p.y+p.z-p.h
def R (p : Point) : Point :=
  ⟨p.h-delta p,delta p-p.x,delta p-p.y,delta p-p.z⟩
def child (p : Point) (m : Mask) := F (signed p m)
def parent (p : Point) := unsigned (R p)
def label (p : Point) := flag (R p)

theorem RF (p : Point) : R (F p) = p := by
  cases p
  simp only [R,F,delta,Point.mk.injEq]
  omega

theorem FR (p : Point) : F (R p) = p := by
  cases p
  simp only [R,F,delta,Point.mk.injEq]
  omega

theorem normF (p : Point) : norm (F p) = norm p := by
  simp only [F,norm]
  grind

theorem F_dvd {p : Point} {k : Int} (v : divides k p) : divides k (F p) := by
  obtain ⟨h,x,y,z⟩ := v
  have t := Int.dvd_add (Int.dvd_add (Int.dvd_add h x) y) z
  exact ⟨Int.dvd_add h t, Int.dvd_sub t x, Int.dvd_sub t y, Int.dvd_sub t z⟩

theorem R_dvd {p : Point} {k : Int} (v : divides k p) : divides k (R p) := by
  obtain ⟨h,x,y,z⟩ := v
  have t := Int.dvd_sub (Int.dvd_add (Int.dvd_add x y) z) h
  exact ⟨Int.dvd_sub h t, Int.dvd_sub t x, Int.dvd_sub t y, Int.dvd_sub t z⟩

theorem restore (p : Point) : child (parent p) (label p) = p := by
  have eq (x : Int) : flipSign (decide (x < 0)) (mag x) = x := by
    by_cases e : x < 0 <;> simp [e, mag, flipSign]
  have h : signed (parent p) (label p) = R p := by
    simp only [signed,parent,label,unsigned,flag,eq]
  rw [child, h, FR]

theorem signed_norm (p : Point) (m : Mask) : norm (signed p m) = norm p := by
  have e (b : Bool) (z : Int) : flipSign b z * flipSign b z = z*z := by
    cases b <;> simp [flipSign] <;> grind
  simp only [norm,signed,e]

theorem signed_dvd {p : Point} {m : Mask} {k : Int}
    (v : divides k (signed p m)) : divides k p := by
  have e (b : Bool) (z : Int) (d : k ∣ flipSign b z) : k ∣ z := by
    unfold flipSign at d
    split at d
    · exact Int.dvd_neg.mp d
    · exact d
  exact ⟨v.1,e _ _ v.2.1,e _ _ v.2.2.1,e _ _ v.2.2.2⟩

theorem root_vertex : Vertex root := by
  refine ⟨by decide,?_,by decide,?_,?_⟩
  · unfold NN
    decide
  · exact fun _ d => d.1
  · unfold Parity
    decide

theorem swap_ok {p : Point} (v : Vertex p) : Vertex (sw p) := by
  refine ⟨v.pos,⟨v.nn.2.1,v.nn.1,v.nn.2.2⟩,?_,?_,?_⟩
  · have h := v.cone
    simp only [sw,norm] at *
    omega
  · exact fun k d => v.prim k ⟨d.1,d.2.2.1,d.2.1,d.2.2.2⟩
  · exact ⟨v.parity.1,v.parity.2.2.1,v.parity.2.1,v.parity.2.2.2⟩

theorem square (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have n : 0 ≤ -z := by omega
    have := Int.mul_nonneg n n
    grind

theorem time_bound {p : Point} (c : norm p = 0) (h : 0 < p.h) :
    p.x+p.y+p.z < 2*p.h := by
  by_cases l : p.x+p.y+p.z < 2*p.h
  · exact l
  have d : 2*p.h ≤ p.x+p.y+p.z := by omega
  have s := Int.mul_le_mul d d (by omega) (by omega)
  have a := square (p.x-p.y)
  have b := square (p.x-p.z)
  have e := square (p.y-p.z)
  have f := Int.mul_pos h h
  unfold norm at c
  grind

theorem strict {p : Point} (v : Vertex p) (ne : p ≠ root) :
    p.x < p.h ∧ p.y < p.h ∧ p.z < p.h ∧ 0 < delta p := by
  obtain ⟨h,⟨a,b,c⟩,q,prim,par⟩ := v
  unfold norm at q
  unfold Parity at par
  have ax := square p.x
  have ay := square p.y
  have zz : 0 < p.z := by omega
  have az := Int.mul_pos zz zz
  have smaller (t : Int) (e : t*t < p.h*p.h) : t < p.h := by
    by_cases l : p.h ≤ t
    · have := Int.mul_le_mul l l (by omega) (by omega)
      omega
    · omega
  have nz : 0 < p.x*p.x+p.y*p.y := by
    by_cases l : 0 < p.x*p.x+p.y*p.y
    · exact l
    have x := Int.mul_eq_zero.mp (show p.x*p.x = 0 by omega)
    have y := Int.mul_eq_zero.mp (show p.y*p.y = 0 by omega)
    have e : (p.h-p.z)*(p.h+p.z) = 0 := by grind
    have e' := Int.mul_eq_zero.mp e
    have d := prim p.h (by simp [divides, show p.x=0 by omega,
      show p.y=0 by omega, show p.z=p.h by omega])
    have u := Int.le_of_dvd (show (0 : Int) < 1 by decide) d
    exfalso
    apply ne
    cases p
    simp only [root,Point.mk.injEq] at *
    omega
  refine ⟨smaller _ (by omega), smaller _ (by omega), smaller _ (by omega),?_⟩
  unfold delta
  have l : 0 < p.x+p.y := by
    by_cases e : 0 < p.x+p.y
    · exact e
    have x : p.x = 0 := by omega
    have y : p.y = 0 := by omega
    simp [x,y] at nz
  have xy := Int.mul_nonneg a b
  have z := Int.mul_pos l zz
  by_cases d : p.x+p.y+p.z ≤ p.h
  · have := Int.mul_le_mul d d (by omega) (by omega)
    grind
  · omega

theorem some_nonneg {p : Point} (v : Vertex p) :
    0 ≤ (R p).x ∨ 0 ≤ (R p).y ∨ 0 ≤ (R p).z := by
  have two (a b c h : Int) (u : 0 ≤ a) (u' : 0 ≤ b) (u'' : 0 ≤ c)
      (l : c ≤ a) (r : c ≤ b) (e : h*h = a*a+b*b+c*c) : h ≤ a+b := by
    by_cases f : h ≤ a+b
    · exact f
    have n := Int.mul_nonneg u u'
    have m := Int.mul_le_mul l r u'' u
    have g : a+b+1 ≤ h := by omega
    have w := Int.mul_le_mul g g (by omega) (by omega)
    grind
  obtain ⟨_,⟨x,y,z⟩,eq,_,_⟩ := v
  unfold norm at eq
  simp only [R,delta]
  by_cases a : p.x ≤ p.y ∧ p.x ≤ p.z
  · have := two _ _ _ p.h y z x a.1 a.2 (by omega)
    omega
  by_cases b : p.y ≤ p.x ∧ p.y ≤ p.z
  · have := two _ _ _ p.h x z y b.1 b.2 (by omega)
    omega
  have := two _ _ _ p.h x y z (by omega) (by omega) (by omega)
  omega

theorem descent {p : Point} (v : Vertex p) (ne : p ≠ root) :
    Vertex (parent p) ∧ (parent p).h < p.h := by
  have s := strict v ne
  have t := time_bound v.cone v.pos
  have nn (x : Int) : 0 ≤ mag x := by unfold mag; split <;> omega
  refine ⟨⟨?_,⟨nn _,nn _,nn _⟩,?_,?_,?_⟩,?_⟩
  · simp only [parent,unsigned,R,delta]
    omega
  · have e : norm (child (parent p) (label p)) = 0 := by rw [restore,v.cone]
    rwa [child,normF,signed_norm] at e
  · intro k d
    have dvd (b : Bool) (x : Int) (h : k ∣ x) : k ∣ flipSign b x := by
      unfold flipSign
      split
      · exact Int.dvd_neg.mpr h
      · exact h
    have e : divides k (child (parent p) (label p)) :=
      F_dvd ⟨d.1,dvd _ _ d.2.1,dvd _ _ d.2.2.1,dvd _ _ d.2.2.2⟩
    rw [restore] at e
    exact v.prim k e
  · have e := v.parity
    simp only [Parity,parent,unsigned,R,delta] at *
    have w (x : Int) : mag x % 2 = x % 2 := by unfold mag; split <;> omega
    simp only [w]
    omega
  · simp only [parent,unsigned,R]
    omega

/-- A column cannot bear a minus sign on a zero entry. -/
def Clean (p : Point) (m : Mask) : Prop :=
  (m.x = true → p.x ≠ 0) ∧ (m.y = true → p.y ≠ 0) ∧ (m.z = true → p.z ≠ 0)

/-- Local form of the published seven-matrix rules. -/
structure Rule (p : Point) (m : Mask) : Prop where
  initial : p = root → m = noneM
  clean : Clean p m
  tie : p.x = p.y → m.y = true → m.x = true
  seven : m.x = false ∨ m.y = false ∨ m.z = false
  nn : NN (child p m)

def TieOK (q : Point) : Prop :=
  (parent q).x = (parent q).y → (label q).y = true → (label q).x = true

instance (q : Point) : Decidable (TieOK q) := by unfold TieOK; infer_instance

theorem inferred_rule {q : Point} (v : Vertex q) (ne : q ≠ root) (t : TieOK q) :
    Rule (parent q) (label q) := by
  refine ⟨?_,?_,t,?_,?_⟩
  · intro e
    have f := restore q
    rw [e] at f
    have g : mag (R q).x = 0 ∧ mag (R q).y = 0 ∧ mag (R q).z = 1 := by
      simp only [parent,unsigned,root,Point.mk.injEq] at e
      exact e.2
    have u (x : Int) (h : mag x = 0) : x = 0 := by
      unfold mag at h
      split at h <;> omega
    have a := u _ g.1
    have b := u _ g.2.1
    by_cases z : (R q).z < 0
    · have k : label q = ⟨false,false,true⟩ := by simp [label,flag,a,b,z]
      rw [k] at f
      exact False.elim (ne f.symm)
    · simp [label,flag,a,b,z,noneM]
  · have n (x : Int) (h : x < 0) : mag x ≠ 0 := by
      unfold mag
      split <;> omega
    simp only [Clean,parent,unsigned,label,flag,decide_eq_true_eq]
    exact ⟨n _,n _,n _⟩
  · have u := some_nonneg v
    simp only [label,flag,decide_eq_false_iff_not]
    omega
  · rw [restore]
    exact v.nn

theorem child_ok {p : Point} {m : Mask} (v : Vertex p) (r : Rule p m) :
    Vertex (child p m) := by
  have e : norm (child p m) = 0 := by rw [child,normF,signed_norm,v.cone]
  refine ⟨?_,r.nn,e,?_,?_⟩
  · have h (b : Bool) (x : Int) (a : 0 ≤ x) : -x ≤ flipSign b x := by
      unfold flipSign
      split <;> omega
    have aa := h m.x p.x v.nn.1
    have bb := h m.y p.y v.nn.2.1
    have cc := h m.z p.z v.nn.2.2
    have := time_bound v.cone v.pos
    simp only [child,F,signed]
    omega
  · intro k d
    have f := R_dvd d
    rw [child,RF] at f
    exact v.prim k (signed_dvd f)
  · have a := v.parity
    have h (b : Bool) (x : Int) : flipSign b x % 2 = x % 2 := by
      unfold flipSign
      split <;> omega
    have := h m.x p.x
    have := h m.y p.y
    have := h m.z p.z
    simp only [Parity,child,F,signed] at *
    omega

theorem parse {p : Point} {m : Mask} (v : Vertex p) (r : Rule p m) :
    parent (child p m) = p ∧ label (child p m) = m ∧ child p m ≠ root ∧
      TieOK (child p m) := by
  have abs (b : Bool) (x : Int) (a : 0 ≤ x) : mag (flipSign b x) = x := by
    unfold mag flipSign
    split <;> split <;> omega
  have bit (b : Bool) (x : Int) (a : 0 ≤ x) (c : b = true → x ≠ 0) :
      decide (flipSign b x < 0) = b := by
    cases b
    · exact decide_eq_false (show ¬ x < 0 by omega)
    · have := c rfl
      exact decide_eq_true (show -x < 0 by omega)
  have pp : parent (child p m) = p := by
    rw [parent,child,RF]
    simp only [unsigned,signed,abs _ _ v.nn.1, abs _ _ v.nn.2.1, abs _ _ v.nn.2.2]
  have mm : label (child p m) = m := by
    rw [label,child,RF]
    have ext (s t : Mask) (a : s.x = t.x) (b : s.y = t.y) (c : s.z = t.z) :
        s = t := by cases s; cases t; simp_all
    exact ext _ _ (bit m.x p.x v.nn.1 r.clean.1) (bit m.y p.y v.nn.2.1 r.clean.2.1)
      (bit m.z p.z v.nn.2.2 r.clean.2.2)
  refine ⟨pp, mm, ?_, ?_⟩
  · intro e
    rw [e] at pp mm
    have f := r.initial pp.symm
    rw [f] at mm
    exact (by decide : label root ≠ noneM) mm
  · rw [TieOK,pp,mm]
    exact r.tie

theorem sw_sw (p : Point) : sw (sw p) = p := rfl

theorem sw_R (p : Point) : R (sw p) = sw (R p) := by
  simp only [R,delta,sw,Point.mk.injEq]
  omega

theorem sw_parent (p : Point) : parent (sw p) = sw (parent p) := by
  rw [parent,sw_R]
  rfl

theorem sw_label (p : Point) :
    label (sw p) = ⟨(label p).y,(label p).x,(label p).z⟩ := by
  rw [label,sw_R]
  rfl

theorem sw_fixed {p : Point} (a : p.x = p.y) : sw p = p := by
  cases p
  simp_all [sw]

theorem same_trans {p q r : Point} (a : Same p q) (b : Same q r) : Same p r := by
  rcases a with e|e <;> rcases b with f|f <;> rw [e,f]
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem same_symm {p q : Point} (a : Same p q) : Same q p := by
  rcases a with e|e
  · exact Or.inl e.symm
  · rw [e]
    exact Or.inr rfl

def choose (p q : Point) : Point :=
  if parent q = p ∧ TieOK q then q else sw q

theorem align {p q : Point} (e : Same p (parent q)) :
    Same (choose p q) q ∧ parent (choose p q) = p ∧ TieOK (choose p q) := by
  unfold choose
  split
  · next h => exact ⟨Or.inl rfl,h⟩
  · next h =>
    refine ⟨Or.inr rfl,?_,?_⟩
    · rw [sw_parent]
      rcases e with u|u
      · rw [u] at h ⊢
        apply sw_fixed
        by_cases z : (parent q).x = (parent q).y
        · exact z
        · exact False.elim (h ⟨rfl,fun a => False.elim (z a)⟩)
      · exact u.symm
    · rw [TieOK,sw_parent,sw_label]
      intro eq lab
      have f : (parent q).x = (parent q).y := Eq.symm eq
      have g : p = parent q := by
        rcases e with u|u
        · exact u
        · rw [u,sw_fixed f]
      exact False.elim (h ⟨g.symm,fun _ _ => lab⟩)

theorem unique_orientation {p q : Point} (a : Same p q) (e : parent p = parent q)
    (t : TieOK p) (u : TieOK q) : p = q := by
  rcases a with f|f
  · exact f
  subst p
  rw [sw_parent] at e
  rw [TieOK,sw_parent,sw_label] at t
  have eq : (parent q).y = (parent q).x := congrArg Point.x e
  have h : (label q).x = (label q).y := by
    have j : (label q).x = true → (label q).y = true := t eq
    have k := u eq.symm
    exact Bool.eq_iff_iff.mpr ⟨j,k⟩
  apply sw_fixed
  have a := restore q
  have b : (child (parent q) (label q)).x = (child (parent q) (label q)).y := by
    simp only [child,F,signed,h,eq]
  rwa [a] at b

inductive Path : Point → List Mask → Prop
  | start : Path root []
  | step {p : Point} {word : List Mask} {m : Mask} :
      Path p word → Rule p m → Path (child p m) (m::word)

theorem path_ok {p : Point} {w : List Mask} (a : Path p w) : Vertex p := by
  induction a with
  | start => exact root_vertex
  | step _ rule ih => exact child_ok ih rule

theorem same_root {p : Point} (a : Same p root) : p = root := a.elim id id

theorem unique_path {p q : Point} {w u : List Mask}
    (a : Path p w) (b : Path q u) (e : Same p q) : p = q ∧ w = u := by
  induction a generalizing q u with
  | start =>
    cases b with
    | start => exact ⟨rfl,rfl⟩
    | step path r =>
      exact False.elim ((parse (path_ok path) r).2.2.1 (same_root (same_symm e)))
  | @step p w m path r ih =>
    obtain ⟨f,g,ne,t⟩ := parse (path_ok path) r
    cases b with
    | start => exact False.elim (ne (same_root e))
    | @step q u l path' r' =>
      obtain ⟨f',g',_,t'⟩ := parse (path_ok path') r'
      have s : Same p q := by
        rw [←f,←f']
        rcases e with h|h
        · rw [h]
          exact Or.inl rfl
        · rw [h,sw_parent]
          exact Or.inr rfl
      obtain ⟨eq,ww⟩ := ih path' s
      have zz := unique_orientation e (f.trans (eq.trans f'.symm)) t t'
      have mm := g.symm.trans ((congrArg label zz).trans g')
      exact ⟨zz, by rw [ww,mm]⟩

/-- Fuel is a guard against ill-formed inputs. No padding is computed. -/
def locate : Nat → Point → Point × List Mask
  | 0, _ => (root,[])
  | n+1, q =>
    if q = root then (root,[]) else
    let a := locate n (parent q)
    let b := choose a.1 q
    (b,label b :: a.2)

theorem located {q : Point} (v : Vertex q) (n : Nat) (f : q.h ≤ (n : Int)) :
    Same (locate n q).1 q ∧ Path (locate n q).1 (locate n q).2 := by
  induction n generalizing q with
  | zero => have := v.pos; omega
  | succ n ih =>
    rw [locate]
    split
    · next e => exact ⟨Or.inl e.symm,Path.start⟩
    · next ne =>
      obtain ⟨vp,less⟩ := descent v ne
      obtain ⟨s,a⟩ := ih vp (by omega)
      obtain ⟨u,b,t⟩ := align s
      have vc : Vertex (choose (locate n (parent q)).1 q) := by
        rcases u with e|e
        · rw [e]; exact v
        · rw [e]; exact swap_ok v
      have nroot : choose (locate n (parent q)).1 q ≠ root := by
        intro h
        have w := same_symm u
        rw [h] at w
        exact ne (same_root w)
      have r := inferred_rule vc nroot t
      rw [←b] at a
      have result := Path.step a r
      rw [restore] at result
      exact ⟨u,result⟩

def address (q : Point) := locate q.h.toNat q

/-- The output is a path in the original orientation. Every admissible
word ending in the given class has exactly this endpoint and this list. -/
theorem locator {q : Point} (v : Vertex q) :
    Same (address q).1 q ∧ Path (address q).1 (address q).2 ∧
    ∀ p w, Same p q → Path p w → (address q).1 = p ∧ (address q).2 = w := by
  obtain ⟨e,a⟩ := located v q.h.toNat (by omega)
  exact ⟨e,a,fun _ _ h b => unique_path a b (same_trans e (same_symm h))⟩

#print axioms descent
#print axioms unique_path
#print axioms locator
end PPQ
