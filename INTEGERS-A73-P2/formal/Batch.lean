import Address

/-! Batching the *raw* inverse, before orienting the even slots.
Positions of the three legs are arbitrary here, with no parity requirement. -/
namespace PPQ.Fast
open PPQ

inductive Order | xyz | xzy | yxz | yzx | zxy | zyx

def perm (s : Order) (p : Point) : Point := match s with
  | .xyz => p
  | .xzy => ⟨p.h,p.x,p.z,p.y⟩
  | .yxz => ⟨p.h,p.y,p.x,p.z⟩
  | .yzx => ⟨p.h,p.y,p.z,p.x⟩
  | .zxy => ⟨p.h,p.z,p.x,p.y⟩
  | .zyx => ⟨p.h,p.z,p.y,p.x⟩

def permM (s : Order) (m : Mask) : Mask := match s with
  | .xyz => m
  | .xzy => ⟨m.x,m.z,m.y⟩
  | .yxz => ⟨m.y,m.x,m.z⟩
  | .yzx => ⟨m.y,m.z,m.x⟩
  | .zxy => ⟨m.z,m.x,m.y⟩
  | .zyx => ⟨m.z,m.y,m.x⟩

theorem perm_R (s : Order) (p : Point) : R (perm s p) = perm s (R p) := by
  cases s <;> simp [R,perm,delta] <;> omega

theorem perm_parent (s : Order) (p : Point) :
    parent (perm s p) = perm s (parent p) := by
  rw [parent,perm_R]
  cases s <;> rfl

theorem perm_label (s : Order) (p : Point) :
    label (perm s p) = permM s (label p) := by
  rw [label,perm_R]
  cases s <;> rfl

structure Entry (h r u v : Int) : Prop where
  pos : 0 < r
  lead : u ≤ h-r
  order : v ≤ u
  nn : 0 ≤ v
  eq : 2*r*h = u*u+v*v+r*r

def pt (h r u v : Int) (b : Bool) : Point :=
  if b then ⟨h,h-r,v,u⟩ else ⟨h,h-r,u,v⟩

def drop (h r u v : Int) := h-(u+v-r)

theorem short {h r u v : Int} (e : Entry h r u v) (small : h < 32*r) :
    5*drop h r u v < 4*h := by
  obtain ⟨pr,a,b,c,f⟩ := e
  have ux : 0 ≤ u := by omega
  have pos : 0 < h := by omega
  have hh := Int.mul_pos pos pos
  have uu := Int.mul_le_mul a a ux (by omega)
  have vv := Int.mul_le_mul b b c ux
  have lo : 2*r ≤ h := by
    by_cases l : 2*r ≤ h
    · exact l
    have g : 0 ≤ h-r := by omega
    have w : 2*(h-r) ≤ h := by omega
    have := Int.mul_le_mul w w (by omega) (by omega)
    grind
  have cross := Int.mul_nonneg (show 0 ≤ h-2*r by omega) (show 0 ≤ 32*r-h by omega)
  have hr := Int.mul_pos pos pr
  have rr := Int.mul_pos pr pr
  have uv := Int.mul_nonneg ux c
  unfold drop
  by_cases l : h+5*r < 5*(u+v)
  · omega
  · have m : 5*(u+v) ≤ h+5*r := by omega
    have := Int.mul_le_mul m m (by omega) (by omega)
    grind

def jumps (u r : Int) : Nat := (u/r-3).toNat

theorem cut {h r u v : Int} (e : Entry h r u v) (big : 32*r ≤ h) :
    2 ≤ jumps u r ∧ 3*r ≤ u-(jumps u r : Int)*r ∧ u-(jumps u r : Int)*r < 4*r := by
  obtain ⟨pr,_,b,c,f⟩ := e
  have vv := Int.mul_le_mul b b c (by omega)
  have rr := Int.mul_pos pr pr
  have hh := Int.mul_le_mul_of_nonneg_left big (show 0 ≤ r by omega)
  have u5 : 5*r ≤ u := by
    by_cases l : 5*r ≤ u
    · exact l
    have d : u ≤ 5*r := by omega
    have := Int.mul_le_mul d d (by omega) (by omega)
    grind
  have a := Int.emod_add_ediv_mul u r
  have m := Int.emod_nonneg u (show r ≠ 0 by omega)
  have k := Int.emod_lt_of_pos u pr
  have l : 5 ≤ u/r := by
    by_cases g : 5 ≤ u/r
    · exact g
    have := Int.mul_le_mul_of_nonneg_right (show u/r ≤ 4 by omega) (show 0 ≤ r by omega)
    omega
  unfold jumps
  rw [Int.toNat_of_nonneg (by omega),Int.sub_mul]
  omega

/-- The invariant at every point in a jump, including its endpoint. -/
structure Zone (h r u v : Int) : Prop where
  pos : 0 < r
  wide : 3*r ≤ u
  order : v ≤ u
  nn : 0 ≤ v
  eq : 2*r*h = u*u+v*v+r*r

theorem dominant {h r u v : Int} (e : Zone h r u v) : h-r > u ∧ u+v < h := by
  obtain ⟨p,a,_,_,f⟩ := e
  have rr := Int.mul_pos p p
  have v1 := square v
  have v2 := square (v-r)
  have d : 2*r ≤ u-r := by omega
  have s := Int.mul_le_mul d d (by omega) (by omega)
  have x : r*(u+r) < r*h := by grind
  have y : r*(u+v) < r*h := by grind
  constructor
  · by_cases l : h-r > u
    · exact l
    have := Int.mul_le_mul_of_nonneg_left (show h ≤ u+r by omega) (show 0 ≤ r by omega)
    omega
  · by_cases l : u+v < h
    · exact l
    have := Int.mul_le_mul_of_nonneg_left (show h ≤ u+v by omega) (show 0 ≤ r by omega)
    omega

theorem next_zone {h r u v : Int} (e : Zone h r u v) (a : 4*r ≤ u) :
    Zone (drop h r u v) r (u-r) (mag (v-r)) := by
  obtain ⟨p,_,b,c,f⟩ := e
  refine ⟨p,by omega,?_,?_,?_⟩
  · unfold mag
    split <;> omega
  · unfold mag
    split <;> omega
  · unfold mag drop
    split <;> grind

def mark (r v : Int) (b : Bool) : Mask :=
  if b then ⟨true,false,decide (v < r)⟩ else ⟨true,decide (v < r),false⟩

theorem one {h r u v : Int} (e : Zone h r u v) (b : Bool) :
    parent (pt h r u v b) = pt (drop h r u v) r (u-r) (mag (v-r)) (!b) ∧
    label (pt h r u v b) = mark r v b := by
  have f := dominant e
  have d := e.wide
  have p := e.pos
  have g : R (pt h r u v b) =
      if b then ⟨drop h r u v,u+v-h,u-r,v-r⟩
      else ⟨drop h r u v,u+v-h,v-r,u-r⟩ := by
    cases b <;> simp [pt,R,drop,delta] <;> omega
  have m1 : mag (u+v-h) = drop h r u v-r := by unfold mag drop; split <;> omega
  have m2 : mag (u-r) = u-r := by unfold mag; split <;> omega
  have q : u+v-h < 0 := by omega
  have l : ¬ u-r < 0 := by omega
  have v' : v-r < 0 ↔ v < r := by omega
  rw [parent,label,g]
  cases b <;> simp [pt,unsigned,mark,flag,m1,m2,q,l,v']

/-- If a jump step has a twin parent, both even signs already agree. -/
theorem no_swap {h r u v : Int} (e : Zone h r u v) (a : 4*r ≤ u)
    (b : Bool) (s : Order) : TieOK (perm s (pt h r u v b)) := by
  have n := next_zone e a
  have l := (dominant n).1
  have u0 := n.order
  have p := e.pos
  have w := e.nn
  rw [TieOK,perm_parent,perm_label,(one e b).1,(one e b).2]
  by_cases small : v < r
  · have g : mag (v-r) < u-r := by unfold mag; split <;> omega
    cases b <;> cases s <;> simp [pt,perm,permM,mark,small] <;> omega
  · cases b <;> cases s <;> simp [pt,perm,permM,mark,small] <;> omega

def parity : Nat → Bool
  | 0 => false
  | n+1 => !(parity n)

def fold (r v : Int) : Nat → Int
  | 0 => v
  | n+1 => mag (fold r v n-r)

def up (p : Point) : Nat → Point
  | 0 => p
  | n+1 => parent (up p n)

theorem prefix_fold (r v : Int) (p : 0 < r) (j : Nat) (a : (j : Int)*r ≤ v) :
    fold r v j = v-(j : Int)*r := by
  induction j with
  | zero => simp [fold]
  | succ j ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at a ⊢
    rw [fold,ih (by omega)]
    unfold mag
    split <;> omega

theorem tail_fold (r v : Int) (p : 0 < r) (j n : Nat)
    (a : (j : Int)*r ≤ v) (b : v-(j : Int)*r < r) :
    fold r v (j+n) = if parity n then r-(v-(j : Int)*r) else v-(j : Int)*r := by
  induction n with
  | zero => exact prefix_fold r v p j a
  | succ n ih =>
    rw [Nat.add_succ,fold,ih,parity]
    cases parity n <;> simp [mag] <;> split <;> omega

theorem period_two (r v : Int) (p : 0 < r) (j n : Nat)
    (a : (j : Int)*r ≤ v) (b : v-(j : Int)*r < r) :
    mark r (fold r v (j+n+2)) (parity (j+n+2)) =
      mark r (fold r v (j+n)) (parity (j+n)) := by
  rw [show j+n+2 = j+(n+2) by omega,tail_fold r v p j (n+2) a b,tail_fold r v p j n a b]
  simp [parity]

theorem raw_jump {h r u v : Int} (e : Zone h r u v) (s : Order)
    (j : Nat) (a : 3*r ≤ u-(j : Int)*r) :
    ∃ g, Zone g r (u-(j : Int)*r) (fold r v j) ∧
      up (perm s (pt h r u v false)) j =
        perm s (pt g r (u-(j : Int)*r) (fold r v j) (parity j)) := by
  induction j with
  | zero => exact ⟨h,by simpa [fold] using e,by simp [up,fold,parity]⟩
  | succ j ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at a ⊢
    have p := e.pos
    obtain ⟨g,z,t⟩ := ih (by omega)
    have n := next_zone z (by omega)
    have r' : u-(j*r+r) = u-j*r-r := by omega
    rw [r',up,t,perm_parent,(one z _).1,fold,parity]
    exact ⟨_,n,rfl⟩

theorem raw_letter {h r u v : Int} (e : Zone h r u v) (s : Order)
    (j : Nat) (a : 4*r ≤ u-(j : Int)*r) :
    label (up (perm s (pt h r u v false)) j) =
      permM s (mark r (fold r v j) (parity j)) ∧
    TieOK (up (perm s (pt h r u v false)) j) := by
  have p := e.pos
  obtain ⟨g,z,t⟩ := raw_jump e s j (by omega)
  rw [t,perm_label,(one z _).2]
  exact ⟨rfl,no_swap z a _ _⟩

def height (r u v : Int) := (u*u+v*v+r*r)/(2*r)

theorem result {h r u v : Int} (e : Entry h r u v) (big : 32*r ≤ h) (s : Order) :
    let j := jumps u r
    let a := u-(j : Int)*r
    let b := fold r v j
    let g := height r a b
    up (perm s (pt h r u v false)) j = perm s (pt g r a b (parity j)) ∧
    64*g < 33*h := by
  obtain ⟨j0,lo,hi⟩ := cut e big
  have p := e.pos
  have nn := Int.mul_nonneg (show 0 ≤ (jumps u r : Int) by omega) (show 0 ≤ r by omega)
  have z : Zone h r u v := ⟨p,by omega,e.order,e.nn,e.eq⟩
  obtain ⟨g,q,t⟩ := raw_jump z s (jumps u r) lo
  have eq : height r (u-(jumps u r : Int)*r) (fold r v (jumps u r)) = g :=
    Int.ediv_eq_of_eq_mul_right (by omega) q.eq.symm
  dsimp only
  rw [eq]
  refine ⟨t,?_⟩
  let u' := u-(jumps u r : Int)*r
  let v' := fold r v (jumps u r)
  have f : 2*r*g = u'*u'+v'*v'+r*r := q.eq
  have l : 0 ≤ u' := by unfold u'; omega
  have b : u' < 4*r := hi
  have vv : v'*v' ≤ u'*u' := Int.mul_le_mul q.order q.order q.nn l
  have uu := Int.mul_lt_mul_of_pos_left b (by show 0 < 4*r; omega)
  have ux := Int.mul_le_mul_of_nonneg_left (show u' ≤ 4*r by omega) l
  have lt : 2*g < 33*r := by
    by_cases m : 2*g < 33*r
    · exact m
    have := Int.mul_le_mul_of_nonneg_left (show 33*r ≤ 2*g by omega) (show 0 ≤ r by omega)
    grind
  omega

#print axioms short
#print axioms cut
#print axioms raw_letter
#print axioms period_two
#print axioms result
end PPQ.Fast
