import Address

/-! Height bounds for paths in the original quadruple tree. -/
namespace PPQ

private theorem concentration (a b c M : Int) (u : a ≤ M) (v : b ≤ M)
    (w : 0 ≤ c) (t : M ≤ a+b) :
    a*a+b*b+c*c ≤ M*M+(a+b+c-M)*(a+b+c-M) := by
  have g := Int.mul_nonneg (show 0 ≤ M-a by omega) (show 0 ≤ M-b by omega)
  have h := Int.mul_nonneg w (show 0 ≤ a+b-M by omega)
  grind

theorem gap {q : Point} (v : Vertex q) (ne : q ≠ root) :
    2*((parent q).h-1) ≤ delta q * delta q := by
  obtain ⟨x,y,z,_⟩ := strict v ne
  have e := some_nonneg v
  simp only [R,delta] at e
  have c := v.cone
  unfold norm at c
  simp only [parent,unsigned,R,delta]
  rcases e with l|l|l
  · have := concentration q.y q.z q.x (q.h-1) (by omega) (by omega) v.nn.1 (by omega)
    grind
  · have := concentration q.x q.z q.y (q.h-1) (by omega) (by omega) v.nn.2.1 (by omega)
    grind
  · have := concentration q.x q.y q.z (q.h-1) (by omega) (by omega) v.nn.2.2 (by omega)
    grind

private theorem advance (k h d : Int) (u : 1 ≤ k) (v : 1 ≤ d) (pe : d % 2 = 0)
    (g : 2*(h-1) ≤ d*d) (ih : k*k+1 ≤ 2*h) :
    (k+1)*(k+1)+1 ≤ 2*(h+d) := by
  have big : k ≤ d := by
    by_cases l : k ≤ d
    · exact l
    · have w : d+1 ≤ k := by omega
      have := Int.mul_le_mul w w (by omega) (by omega)
      grind
  by_cases eq : d = k
  · subst k
    have w : d = 2*(d/2) := by omega
    have even : d*d = 2*(2*(d/2)*(d/2)) := by
      calc
        d*d = (2*(d/2))*(2*(d/2)) := congrArg (fun x : Int => x*x) w
        _ = _ := by grind
    have better : d*d+2 ≤ 2*h := by omega
    grind
  · have larger : k+1 ≤ d := by omega
    grind

/-- At depth k the height is at least 1+floor((k+1)^2/2). -/
theorem depth_bound {p : Point} {w : List Mask} (a : Path p w) :
    ((w.length : Int)+1)*((w.length : Int)+1)+1 ≤ 2*p.h := by
  induction a with
  | start => decide
  | @step p w m path r ih =>
    obtain ⟨e,_,ne,_⟩ := parse (path_ok path) r
    have v := child_ok (path_ok path) r
    have g := gap v ne
    have d := (strict v ne).2.2.2
    have f : delta (child p m) % 2 = 0 := by
      have := v.parity
      unfold Parity at this
      unfold delta
      omega
    rw [e] at g
    have h := advance (w.length+1) p.h (delta (child p m)) (by omega) d f g ih
    have eh : (child p m).h - delta (child p m) = p.h := congrArg Point.h e
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one]
    rw [show p.h + delta (child p m) = (child p m).h by omega] at h
    exact h

def evenPoint (j : Int) : Point := ⟨2*j*j+2*j+1,2*j*j+2*j,0,2*j+1⟩
def oddPoint (j : Int) : Point := ⟨2*j*j+4*j+3,2*j*j+4*j+2,2*j+2,1⟩
def m2 : Mask := ⟨true,false,false⟩
def m24 : Mask := ⟨true,false,true⟩

private theorem even_next {j : Int} {w : List Mask} (hj : 0 ≤ j)
    (a : Path (evenPoint j) w) :
    ∃ m, Path (oddPoint j) (m::w) := by
  by_cases e : j = 0
  · subst j
    refine ⟨noneM,?_⟩
    have r : Rule (evenPoint 0) noneM := by
      refine ⟨fun _ => rfl,?_,?_,?_,?_⟩
      · unfold Clean
        decide
      · decide
      · decide
      · unfold NN
        decide
    exact Path.step a r
  have jj := square j
  have step : child (evenPoint j) m2 = oddPoint j := by
    simp [child,F,signed,evenPoint,m2,flipSign,oddPoint]
    all_goals grind
  have r : Rule (evenPoint j) m2 := by
    refine ⟨?_,?_,?_,Or.inr (Or.inl rfl),?_⟩
    · simp only [evenPoint,root,Point.mk.injEq]
      intro h
      exfalso
      omega
    · simp [Clean,m2,evenPoint]
      grind
    · simp [m2]
    · rw [step]
      simp only [NN,oddPoint]
      grind
  exact ⟨m2,step ▸ Path.step a r⟩

private theorem odd_next {j : Int} {w : List Mask} (hj : 0 ≤ j)
    (a : Path (oddPoint j) w) : Path (evenPoint (j+1)) (m24::w) := by
  have jj := square j
  have step : child (oddPoint j) m24 = evenPoint (j+1) := by
    simp [child,F,signed,oddPoint,m24,flipSign,evenPoint]
    all_goals grind
  have r : Rule (oddPoint j) m24 := by
    refine ⟨?_,?_,?_,Or.inr (Or.inl rfl),?_⟩
    · simp only [oddPoint,root,Point.mk.injEq]
      intro h
      exfalso
      grind
    · simp [Clean,m24,oddPoint]
      grind
    · simp [m24]
    · rw [step]
      simp only [NN,evenPoint]
      grind
  rw [←step]
  exact Path.step a r

theorem ray (j : Nat) :
    (∃ w, Path (evenPoint j) w ∧ w.length = 2*j) ∧
    (∃ w, Path (oddPoint j) w ∧ w.length = 2*j+1) := by
  have first (i : Nat) : ∃ w, Path (evenPoint i) w ∧ w.length = 2*i := by
    induction i with
    | zero => exact ⟨[],Path.start,rfl⟩
    | succ i ih =>
      obtain ⟨w,a,e⟩ := ih
      obtain ⟨m,b⟩ := even_next (by omega) a
      rw [Int.natCast_succ]
      exact ⟨_,odd_next (by omega) b,by simp only [List.length_cons]; omega⟩
  refine ⟨first j,?_⟩
  obtain ⟨w,a,e⟩ := first j
  obtain ⟨m,b⟩ := even_next (by omega) a
  exact ⟨_,b,by simp [e]⟩

/-- For every depth the asserted lower bound on height is attained. -/
theorem sharp (k : Nat) :
    ∃ p w, Path p w ∧ w.length = k ∧
      2*p.h ≤ ((k : Int)+1)*((k : Int)+1)+2 := by
  obtain ⟨⟨u,a,h⟩,⟨w,b,t⟩⟩ := ray (k/2)
  by_cases eq : k = 2*(k/2)
  · refine ⟨_,_,a,by omega,?_⟩
    have e : (k : Int) = 2*((k/2 : Nat) : Int) := by omega
    rw [e]
    unfold evenPoint
    grind
  · refine ⟨_,_,b,by omega,?_⟩
    have e : (k : Int) = 2*((k/2 : Nat) : Int)+1 := by omega
    rw [e]
    unfold oddPoint
    grind



private theorem min_parent {q : Point} (v : Vertex q) (ne : q ≠ root)
    (k : Int) (hk : 0 ≤ k) (s : 2*q.h ≤ (k+1)*(k+1)+2) :
    2*(parent q).h ≤ k*k+2 := by
  have d := (strict v ne).2.2.2
  have g := gap v ne
  by_cases e : delta q ≤ k
  · have := Int.mul_le_mul e e (by omega) hk
    omega
  · have z : (parent q).h = q.h - delta q := rfl
    have l : k+1 ≤ delta q := by omega
    grind

private theorem after_even {j : Int} {m : Mask} (hj : 0 ≤ j)
    (r : Rule (evenPoint j) m) (b : (child (evenPoint j) m).h ≤ (oddPoint j).h) :
    child (evenPoint j) m = oddPoint j := by
  by_cases e : j = 0
  · subst j
    rw [r.initial rfl]
    rfl
  have jj := square j
  have l : 1 ≤ j := by omega
  have p := Int.mul_pos l l
  obtain ⟨_,clean,_,_,nn⟩ := r
  rcases m with ⟨a,t,c⟩
  cases t
  · cases a <;> cases c <;>
      simp [NN,child,F,signed,evenPoint,oddPoint,flipSign] at b nn ⊢ <;> grind
  · simp [Clean,evenPoint] at clean

private theorem after_odd {j : Int} {m : Mask} (hj : 0 ≤ j)
    (r : Rule (oddPoint j) m) (b : (child (oddPoint j) m).h ≤ (evenPoint (j+1)).h) :
    child (oddPoint j) m = evenPoint (j+1) := by
  have jj := square j
  have extra := Int.mul_nonneg hj (show 0 ≤ j+1 by omega)
  obtain ⟨_,_,tie,seven,nn⟩ := r
  rcases m with ⟨a,t,c⟩
  cases a <;> cases t <;> cases c <;>
    simp [NN,child,F,signed,evenPoint,oddPoint,flipSign] at b nn tie seven ⊢ <;> grind

def minimumPoint (k : Nat) :=
  if k % 2 = 0 then evenPoint (k/2 : Nat) else oddPoint (k/2 : Nat)

theorem rigid {p : Point} {w : List Mask} (a : Path p w)
    (b : 2*p.h ≤ ((w.length : Int)+1)*((w.length : Int)+1)+2) :
    p = minimumPoint w.length := by
  induction a with
  | start => rfl
  | @step p w m path r ih =>
    have v := path_ok path
    obtain ⟨e,_,ne,_⟩ := parse v r
    simp only [List.length_cons,Int.natCast_succ] at b ⊢
    have bound := min_parent (child_ok v r) ne (w.length+1) (by omega) b
    rw [e] at bound
    have eq := ih bound
    subst p
    unfold minimumPoint at *
    by_cases f : w.length % 2 = 0
    · rw [if_pos f,if_neg (show (w.length+1)%2 ≠ 0 by omega),
        show (w.length+1)/2 = w.length/2 by omega]
      rw [if_pos f] at r b
      apply after_even (by omega) r
      have z : (w.length : Int) = 2*((w.length/2 : Nat) : Int) := by omega
      rw [z] at b
      unfold oddPoint
      grind
    · rw [if_neg f,if_pos (show (w.length+1)%2 = 0 by omega),
        show (w.length+1)/2 = w.length/2+1 by omega, Int.natCast_succ]
      rw [if_neg f] at r b
      apply after_odd (by omega) r
      have z : (w.length : Int) = 2*((w.length/2 : Nat) : Int)+1 := by omega
      rw [z] at b
      unfold evenPoint
      grind



def largest : Nat → Point
  | 0 => root
  | n+1 => child (largest n) noneM

def legSum (p : Point) := p.x+p.y+p.z

theorem all_zero (n : Nat) : Path (largest n) (List.replicate n noneM) := by
  induction n with
  | zero => exact Path.start
  | succ n ih =>
    have v := path_ok ih
    have h := v.pos
    have t := v.nn
    unfold NN at t
    have r : Rule (largest n) noneM := by
      refine ⟨fun _ => rfl,?_,?_,Or.inl rfl,?_⟩
      · simp [Clean,noneM]
      · simp [noneM]
      · simp [NN,child,F,signed,flipSign,noneM]
        omega
    rw [largest,List.replicate_succ]
    exact Path.step ih r

theorem maximum {p : Point} {w : List Mask} (a : Path p w) :
    p.h ≤ (largest w.length).h ∧ legSum p ≤ legSum (largest w.length) ∧
    (p.h = (largest w.length).h → w = List.replicate w.length noneM) := by
  induction a with
  | start => exact ⟨Int.le_refl _,Int.le_refl _,fun _ => rfl⟩
  | @step p w m path r ih =>
    obtain ⟨a,b,c⟩ := ih
    have smaller (x : Int) (f : Bool) (h : 0 ≤ x) (d : f = true → x ≠ 0) :
        flipSign f x ≤ x ∧ (flipSign f x = x → f = false) := by
      cases f
      · simp [flipSign]
      · have := d rfl
        simp [flipSign]
        omega
    obtain ⟨nx,ny,nz⟩ := (path_ok path).nn
    obtain ⟨x,ex⟩ := smaller _ _ nx r.clean.1
    obtain ⟨y,ey⟩ := smaller _ _ ny r.clean.2.1
    obtain ⟨z,ez⟩ := smaller _ _ nz r.clean.2.2
    rw [List.length_cons,largest]
    unfold legSum at b
    simp only [child,F,signed,noneM,legSum]
    have zero (k : Int) : flipSign false k = k := rfl
    simp only [zero]
    refine ⟨by omega,by omega,?_⟩
    intro eq
    have u := c (by omega)
    have em : m = noneM := by
      have f := ex (by omega)
      have g := ey (by omega)
      have h := ez (by omega)
      cases m
      simp only [noneM,Mask.mk.injEq]
      exact ⟨f,g,h⟩
    rw [List.replicate_succ,em,u,List.length_replicate]
    rfl

theorem max_rec (n : Nat) : (largest (n+2)).h = 4*(largest (n+1)).h - (largest n).h := by
  rw [largest,largest]
  simp [child,F,signed,flipSign,noneM]
  omega

#print axioms gap
#print axioms depth_bound
#print axioms sharp
#print axioms rigid
#print axioms all_zero
#print axioms maximum
#print axioms max_rec
end PPQ
