import Mathlib

namespace TriangleFreeTransition.Cap79Scalar
open Finset

def wi : ℕ → ℕ
  | 0 | 1 => 1000000 | 2 => 133884 | 3 => 59219 | 4 => 31221 | 5 => 16503
  | 6 => 7420 | 7 => 2358 | _ => 0

def wq (n : ℕ) : ℚ := (wi n : ℚ)/1000000
def segment (s t : ℕ) : ℚ × ℚ :=
  let a := (wq t/t-wq s/s)/(1/(t:ℚ)-1/(s:ℚ))
  (a,wq s/s-a/s)

def lower : List (ℚ × ℚ) :=
  [segment 41 8,segment 8 7,segment 7 6,segment 6 5,segment 5 4,segment 4 3,segment 3 2]

theorem rowLines (s : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 41) :
    (∀ v ∈ lower, v.1*(1/(s:ℚ))+v.2 ≤ wq s/s) ∧
    wq s/s ≤ (segment 41 2).1*(1/(s:ℚ))+(segment 41 2).2 := by
  have certified : (List.range 40).all (fun i =>
    (lower.all (fun v => decide (v.1*(1/((i+2:ℕ):ℚ))+v.2 ≤ wq (i+2)/(i+2:ℕ)))) &&
    decide (wq (i+2)/(i+2:ℕ) ≤ (segment 41 2).1*(1/((i+2:ℕ):ℚ))+(segment 41 2).2)) = true :=
    by decide +kernel
  have h := List.all_eq_true.mp certified (s-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hs] at h
  simpa only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using h

/-- Integer numerator of the continuation after a specified number of draws. -/
def raw : ℕ → ℕ → ℕ → ℕ
  | 0, _, j => wi j
  | h+1,v,j => (v-min v j)*raw h v j + min v j*raw h v (j-1)

def back (n h v : ℕ) : ℕ → ℕ
  | 0 => raw h v n
  | 1 => max (raw h v (n-1)) (raw h v n)
  | k+2 => max (raw h v (n-(k+2))) (2*back n h v (k+1)-back n h v k)

def reward (n h v k : ℕ) : ℚ := (back n h v (n-k) : ℚ)/(1000000*v^h)

private theorem backFacts (n h v : ℕ) (i : ℕ) :
    back n h v i ≤ back n h v (i+1) ∧
    2*back n h v (i+1) ≤ back n h v (i+2)+back n h v i ∧
    raw h v (n-i) ≤ back n h v i := by
  have cv (k : ℕ) : 2*back n h v (k+1) ≤ back n h v (k+2)+back n h v k := by
    have h := le_max_right (raw h v (n-(k+2))) (2*back n h v (k+1)-back n h v k)
    change _ ≤ max _ _ + _
    omega
  refine ⟨?_,cv i,?_⟩
  · induction i with
    | zero => exact le_max_right _ _
    | succ k ih =>
      change back n h v (k+1) ≤ back n h v (k+2)
      have := cv k
      omega
  · cases i with
    | zero => simp [back]
    | succ k => cases k <;> exact le_max_left _ _

theorem shape (n h v : ℕ) (_hn : n ≤ 41) (_hh : h=0 ∨ h=4)
    (hv : 2≤v) (_hv' : v≤41) :
    Antitone (fun k => (reward n h v k : ℝ)) ∧
    Monotone (fun k => (reward n h v (k+1):ℝ)-(reward n h v k:ℝ)) ∧
    ∀ k ≤ n, (raw h v k:ℝ)/(1000000*v^h) ≤ (reward n h v k:ℝ) := by
  have mono : Monotone (back n h v) := monotone_nat_of_le_succ (fun k => (backFacts n h v k).1)
  have vp : (0:ℝ) < v := by exact_mod_cast (show 0<v by omega)
  have pos : (0:ℝ) < 1000000*v^h := by positivity
  refine ⟨?_,?_,?_⟩
  · intro a b ab
    unfold reward
    push_cast
    apply div_le_div_of_nonneg_right _ pos.le
    exact_mod_cast mono (show n-b ≤ n-a by omega)
  · apply monotone_nat_of_le_succ
    intro k
    unfold reward
    push_cast
    suffices grouped : ((back n h v (n-(k+1)) : ℝ) + back n h v (n-(k+1))) ≤
        (back n h v (n-(k+2)) : ℝ)+back n h v (n-k) by
      have div := div_le_div_of_nonneg_right grouped pos.le
      rw [add_div,add_div] at div
      linarith only [div]
    by_cases hk : k+2 ≤ n
    · let i := n-(k+2)
      have x : n-(k+1)=i+1 := by dsimp [i]; omega
      have y : n-k=i+2 := by dsimp [i]; omega
      rw [x,y]
      exact_mod_cast (by have := (backFacts n h v i).2.1; omega :
        back n h v (i+1)+back n h v (i+1) ≤ back n h v i+back n h v (i+2))
    · have x : n-(k+1)=0 := by omega
      have y : n-(k+2)=0 := by omega
      rw [x,y]
      exact_mod_cast Nat.add_le_add_left (mono (Nat.zero_le (n-k))) _
  · intro k hk
    unfold reward
    push_cast
    apply div_le_div_of_nonneg_right _ pos.le
    exact_mod_cast (show raw h v k ≤ back n h v (n-k) by
      simpa only [Nat.sub_sub_self hk] using (backFacts n h v (n-k)).2.2)

def chooseFast (n k : ℕ) :=
  if k ≤ n then n.factorial / (k.factorial*(n-k).factorial) else 0

private theorem choose_eq (n k : ℕ) : chooseFast n k = n.choose k := by
  by_cases h : k ≤ n
  · simp [chooseFast,h,Nat.choose_eq_factorial_div_factorial h]
  · simp [chooseFast,h,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

def mass (n h v : ℕ) (p : ℚ) : ℚ :=
  ∑ k ∈ range (n+1), (chooseFast n k : ℚ)*p^k*(1-p)^(n-k)*reward n h v k

theorem mass_eq (n h v : ℕ) (p : ℚ) :
    (mass n h v p : ℝ) = ∑ k ∈ range (n+1),
    (n.choose k : ℝ)*(p:ℝ)^k*(1-(p:ℝ))^(n-k)*(reward n h v k:ℝ) := by
  unfold mass
  push_cast
  simp only [choose_eq]

noncomputable def loss (n N h : ℕ) (r u : ℝ) : ℝ :=
  min ((N:ℝ)-h+0.551314*(r-(h:ℝ)/41)+1.652736*u)
    (n*(1+1/(2*((n:ℝ)-1)))*(r-(h:ℝ)/41))

structure Profile (m N : ℕ) (r u p t z : ℝ) : Prop where
  rlo : (N:ℝ)/41 ≤ r
  rhi : r ≤ (N:ℝ)/2
  ulo : 0 ≤ u
  uhi : u ≤ (N:ℝ)/2*0.133884
  bot : ∀ v ∈ lower, (v.1:ℝ)*r+(v.2:ℝ)*N ≤ u
  top : u ≤ ((segment 41 2).1:ℝ)*r+((segment 41 2).2:ℝ)*N
  pair : max 0 ((m+r)*(m+u)-m-u/2) ≤ p
  triple : max 0 ((m+u)*max 0 ((m+r)^2-m-r/2)-2*(m+r)*(m+u/2)+2*m) ≤ t
  one : z ≤ 1
  bin : ∀ h v : ℕ, (h=0 ∨ (h=4 ∧ 4≤N ∧ (v=2 ∨ ((v:ℝ)-1)*(r-3/41) < N-3))) →
    2≤v → v≤41 → ∀ a : ℚ, 0≤a → a≤1 →
    (a:ℝ) ≤ Real.exp (-(loss (41-m) N h r u)/((41-m:ℕ):ℝ)) →
    z ≤ (mass (41-m) h v a:ℝ)

end TriangleFreeTransition.Cap79Scalar
