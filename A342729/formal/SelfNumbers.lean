import Init

/-!
# The density in OEIS A342729

Two base -4 digits give a recursion on natural numbers. The public statements
use an unbounded quantifier for "has no generator". No enumeration cutoff
occurs in the proof. All indices in the count are positive.
-/
namespace SelfNumbers

/-- Removing the two low digits gives a nonnegative quotient. -/
def high (n : Nat) : Nat := (n + 12) / 16
def tens (n : Nat) : Nat := 4 * high n - n / 4
def units (n : Nat) : Nat := n % 4

theorem high_half (n : Nat) : 2 * high n ≤ n := by
  unfold high
  omega

theorem digit_bounds (n : Nat) :
    tens n < 4 ∧ units n < 4 ∧ n + 4 * tens n = 16 * high n + units n := by
  unfold tens high units
  omega

/-- Base -4 digit sum. The low pair represents units - 4 * tens. -/
def s (n : Nat) : Nat :=
  if n = 0 then 0 else s (high n) + tens n + units n
termination_by n
decreasing_by have := high_half n; omega

@[simp] theorem s_zero : s 0 = 0 := by rw [s]; rfl

theorem s_pair (n : Nat) : s n = s (high n) + tens n + units n := by
  by_cases h : n = 0
  · subst n
    change s 0 = s 0 + 0 + 0
    rfl
  · rw [s, if_neg h]

theorem step (n : Nat) : s (n + 1) = s n + 1 ∨ s (n + 1) + 4 = s n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [s_pair (n+1), s_pair n]
    by_cases e : high (n+1) = high n
    · rw [e]
      unfold tens units high at *
      omega
    · have h : high (n+1) = high n + 1 := by unfold high at *; omega
      have r := ih (high n) (by unfold high at *; omega)
      have zero : tens n = 0 ∧ units n = 3 ∧ tens (n+1) = 3 ∧ units (n+1) = 0 := by
        unfold tens units high at *
        omega
      rw [h]
      omega

def gen (n : Nat) : Nat := n + s n
def center (m : Nat) : Nat := 16 * m + s m
def cut (m : Nat) : Nat := center m + 4
def IsSelf (n : Nat) : Prop := ∀ k, gen k ≠ n

theorem gap (m : Nat) :
    center (m+1) = center m + 17 ∨ center (m+1) = center m + 12 := by
  unfold center
  have := step m
  omega

theorem spacing {i j : Nat} (h : i ≤ j) : center i + 12 * (j-i) ≤ center j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; omega
  | succ j ih =>
    by_cases h' : i = j+1
    · subst i; omega
    have := gap j
    have := ih (by omega)
    omega

theorem gen_pair (n : Nat) : gen n + 3 * tens n = center (high n) + 2 * units n := by
  unfold gen center
  rw [s_pair n]
  have := digit_bounds n
  omega

theorem realize {m a d : Nat} (ha : a < 4) (hd : d < 4) (hm : m > 0 ∨ a = 0) :
    gen (16*m + d - 4*a) + 3*a = center m + 2*d := by
  have g := gen_pair (16*m + d - 4*a)
  have h : high (16*m + d - 4*a) = m := by unfold high; omega
  have t : tens (16*m + d - 4*a) = a := by unfold tens; rw [h]; omega
  have u : units (16*m + d - 4*a) = d := by unfold units; omega
  rwa [h, t, u] at g

/-- The image at a positive centre covers [-7,4] and also -9. -/
theorem covered {m x : Nat} (hm : 0 < m) (hs : IsSelf x) :
    (x + 7 < center m ∨ center m + 4 < x) ∧ x + 9 ≠ center m := by
  have avoid (a d : Nat) (ha : a < 4) (hd : d < 4) :
      x + 3*a ≠ center m + 2*d := by
    have g := realize ha hd (Or.inl hm)
    have hh := hs (16*m + d - 4*a)
    omega
  have h00 := avoid 0 0 (by decide) (by decide)
  have h01 := avoid 0 1 (by decide) (by decide)
  have h02 := avoid 0 2 (by decide) (by decide)
  have h10 := avoid 1 0 (by decide) (by decide)
  have h11 := avoid 1 1 (by decide) (by decide)
  have h12 := avoid 1 2 (by decide) (by decide)
  have h13 := avoid 1 3 (by decide) (by decide)
  have h20 := avoid 2 0 (by decide) (by decide)
  have h21 := avoid 2 1 (by decide) (by decide)
  have h22 := avoid 2 2 (by decide) (by decide)
  have h30 := avoid 3 0 (by decide) (by decide)
  have h31 := avoid 3 1 (by decide) (by decide)
  have h32 := avoid 3 2 (by decide) (by decide)
  omega

/-- A generator in one of the three holes would need invalid low digits. -/
theorem holes {m x : Nat} (hg : center (m+1) = center m + 17)
    (hx : x = center m + 5 ∨ x = center m + 7 ∨ x = center m + 9) : IsSelf x := by
  intro k h
  have g := gen_pair k
  have d := digit_bounds k
  by_cases h0 : high k < m
  · have := spacing (Nat.le_of_lt h0)
    omega
  by_cases h1 : high k = m
  · rw [h1] at g
    omega
  by_cases h2 : high k = m+1
  · rw [h2] at g
    omega
  have := spacing (show m+1 ≤ high k by omega)
  omega

theorem classification (m x : Nat) (lo : cut m < x) (hi : x ≤ cut (m+1)) :
    IsSelf x ↔ center (m+1) = center m + 17 ∧
      (x = center m + 5 ∨ x = center m + 7 ∨ x = center m + 9) := by
  constructor
  · intro hs
    have cov := covered (m:=m+1) (Nat.succ_pos m) hs
    have g := gap m
    have h6 := realize (m:=m) (a:=0) (d:=3) (by decide) (by decide) (Or.inr rfl)
    have miss := hs (16*m+3-4*0)
    unfold cut at lo hi
    omega
  · rintro ⟨g, hx⟩
    exact holes g hx

open Classical in
/-- H(n) counts the self numbers among 1,...,n. -/
noncomputable def H : Nat → Nat
  | 0 => 0
  | n+1 => H n + if IsSelf (n+1) then 1 else 0

theorem initial_self {n : Nat} (hn : n = 1 ∨ n = 3) : IsSelf n := by
  intro k h
  unfold gen at h
  have hk : k ≤ 3 := by omega
  rw [s_pair k] at h
  have hk0 : high k = 0 := by unfold high; omega
  have hk1 : tens k = 0 := by unfold tens high; omega
  have hk2 : units k = k := by unfold units; omega
  rw [hk0, s_zero, hk1, hk2] at h
  omega

theorem first : H (cut 0) = 2 := by
  have h1 : IsSelf 1 := initial_self (Or.inl rfl)
  have h2 : ¬ IsSelf 2 := fun h => h 1 (by simp [gen, s, high, tens, units])
  have h3 : IsSelf 3 := initial_self (Or.inr rfl)
  have h4 : ¬ IsSelf 4 := fun h => h 2 (by simp [gen, s, high, tens, units])
  have h0 : cut 0 = 4 := by simp [cut, center]
  rw [h0]
  simp [H, h1, h2, h3, h4]

theorem partial_count (m r : Nat) (hr : cut m + r ≤ cut (m+1)) :
    H (cut m + r) = H (cut m) +
      if center (m+1) = center m + 17 then min 3 ((r+1)/2) else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih (by omega)
    rw [← Nat.add_assoc, H, prev, classification m (cut m + r + 1) (by omega) (by omega)]
    unfold cut
    split <;> split <;> omega

theorem exact_count (m : Nat) :
    5 * H (cut m) = 10 + 12*m + 3*s m := by
  induction m with
  | zero => rw [first, s_zero]
  | succ m ih =>
    have g := gap m
    have hcut : cut m + (cut (m+1) - cut m) = cut (m+1) := by unfold cut; omega
    have p := partial_count m (cut (m+1) - cut m) (Nat.le_of_eq hcut)
    rw [hcut] at p
    change 5 * H (cut (m+1)) = _
    rw [p]
    unfold cut center at *
    split <;> omega

theorem locate (n : Nat) (h : 4 ≤ n) : ∃ m, cut m ≤ n ∧ n < cut (m+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h4 : n < 4
    · refine ⟨0, ?_⟩
      have : cut 0 = 4 := by simp [cut, center]
      have : 16 ≤ cut (0+1) := by unfold cut center; omega
      omega
    obtain ⟨m, hl, hr⟩ := ih (by omega)
    by_cases ht : n+1 < cut (m+1)
    · exact ⟨m, by omega, ht⟩
    refine ⟨m+1, by omega, ?_⟩
    have := gap (m+1)
    unfold cut at *
    omega

theorem discrepancy {m n : Nat} (hl : cut m ≤ n) (hr : n < cut (m+1)) :
    3*n ≤ 20 * H n ∧ 20 * H n ≤ 3*n + 9*s m + 73 := by
  have h : cut m + (n - cut m) = n := by omega
  have p := partial_count m (n - cut m) (by omega)
  rw [h] at p
  have e := exact_count m
  have g := gap m
  rw [p]
  unfold cut center at *
  split <;> omega

theorem s_le (n : Nat) : s n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => have := step n; omega

/-- An elementary sublinearity estimate, avoiding real-analysis imports. -/
theorem small_sum (k : Nat) : ∃ C : Nat, ∀ n : Nat, k * s n ≤ n + C := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 6*(k+1), fun n => ?_⟩
    have bd : s n ≤ s (high n) + 6 := by
      rw [s_pair n]
      have := digit_bounds n
      omega
    have mul := Nat.mul_le_mul_left (k+1) bd
    rw [Nat.mul_add, Nat.succ_mul k (s (high n)), Nat.mul_comm (k+1) 6] at mul
    have := hc (high n)
    have := s_le (high n)
    have := high_half n
    omega

/-- Natural density p/q in an integer-only epsilon formulation.
For each k > 0 the absolute difference between H(n)/n and p/q is at most
1/(q*k) for all sufficiently large n. -/
def HasDensity (count : Nat → Nat) (p q : Nat) : Prop :=
  0 < q ∧ ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n ≥ N,
    k * (q * count n) ≤ k * (p * n) + n ∧ k * (p * n) ≤ k * (q * count n) + n

/-- Answer to the density question in OEIS A342729. -/
theorem density : HasDensity H 3 20 := by
  refine ⟨by decide, fun k _ => ?_⟩
  obtain ⟨C, hc⟩ := small_sum (9*k)
  refine ⟨2*(C + k*73) + 4, fun n hn => ?_⟩
  obtain ⟨m, hl, hr⟩ := locate n (by omega)
  obtain ⟨lo, hi⟩ := discrepancy hl hr
  have h₁ := Nat.mul_le_mul_left k hi
  have h₂ := Nat.mul_le_mul_left k lo
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc k 9, Nat.mul_comm k 9] at h₁
  have := hc m
  unfold cut center at hl
  omega

#print axioms classification
#print axioms exact_count
#print axioms discrepancy
#print axioms density

/-! ## From binary expansions in base i-1 to the preceding digit sum -/

/-- Least significant bit first. The pair is (real part, imaginary part). -/
def value : List Bool → Int × Int
  | [] => (0,0)
  | d :: l => ((if d then 1 else 0) - (value l).1 - (value l).2,
              (value l).1 - (value l).2)

def weight : List Bool → Nat
  | [] => 0
  | d :: l => (if d then 1 else 0) + weight l

theorem zero_weight {l : List Bool} (h : value l = (0,0)) : weight l = 0 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    cases d <;> simp [value, weight] at h ⊢
    · apply ih
      apply Prod.ext <;> simp <;> omega
    · omega

theorem same_weight {l r : List Bool} (h : value l = value r) :
    weight l = weight r := by
  induction l generalizing r with
  | nil => exact (zero_weight h.symm).symm
  | cons d l ih =>
    cases r with
    | nil => exact zero_weight h
    | cons e r =>
      cases d <;> cases e <;> simp [value, weight] at h ⊢
      · apply ih
        apply Prod.ext <;> omega
      · omega
      · omega
      · apply ih
        apply Prod.ext <;> omega

/-- Prepend the bits of one base -4 digit. -/
def pack (d : Nat) (l : List Bool) : List Bool :=
  decide (d % 2 = 1) :: false :: decide (2 ≤ d) :: decide (2 ≤ d) :: l

theorem pack_spec {d : Nat} (hd : d < 4) (l : List Bool) :
    value (pack d l) = ((d:Int) - 4*(value l).1, -4*(value l).2) ∧
    weight (pack d l) = d + weight l := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with h | h | h | h <;> subst d <;>
    simp [pack, value, weight] <;> omega

theorem expansion (n : Nat) :
    ∃ l : List Bool, value l = ((n:Int),0) ∧ weight l = s n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨[], by simp [value, weight]⟩
    have := high_half n
    obtain ⟨l, hv, hw⟩ := ih (high n) (by omega)
    obtain ⟨ht, hu, he⟩ := digit_bounds n
    obtain ⟨vt, wt⟩ := pack_spec ht l
    obtain ⟨vu, wu⟩ := pack_spec hu (pack (tens n) l)
    refine ⟨pack (units n) (pack (tens n) l), ?_, ?_⟩
    · rw [vu, vt, hv]
      apply Prod.ext <;> simp <;> omega
    · rw [wu, wt, hw, s_pair n]
      omega

/-- Direct statement using any finite binary representation of k in base i-1. -/
def IsComplexSelf (n : Nat) : Prop :=
  ∀ (k : Nat) (l : List Bool), value l = ((k:Int),0) → k + weight l ≠ n

theorem equiv_self (n : Nat) : IsComplexSelf n ↔ IsSelf n := by
  constructor
  · intro h k
    obtain ⟨l, hv, hw⟩ := expansion k
    unfold gen
    rw [← hw]
    exact h k l hv
  · intro h k l hv
    obtain ⟨r, hr, hw⟩ := expansion k
    rw [same_weight (hv.trans hr.symm), hw]
    exact h k

open Classical in
noncomputable def complexCount : Nat → Nat
  | 0 => 0
  | n+1 => complexCount n + if IsComplexSelf (n+1) then 1 else 0

theorem complex_eq : complexCount = H := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [complexCount, H, ih]
    by_cases h : IsSelf (n+1)
    · rw [if_pos ((equiv_self _).mpr h), if_pos h]
    · rw [if_neg (mt (equiv_self _).mp h), if_neg h]

theorem A342729 : HasDensity complexCount 3 20 := by
  rw [complex_eq]
  exact density

#print axioms equiv_self
#print axioms A342729

end SelfNumbers
