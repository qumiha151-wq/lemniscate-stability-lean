import Migration.Carrier.MovingDensity.WeightPreservation

/-! # Factorial bounds for every logarithmic derivative and joint complex analyticity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}

def major (N B : ℝ) (j : ℕ) := (j.factorial:ℝ)*B^j*N

theorem major_nonneg (a : 0≤N) (b : 0≤B) (i : ℕ) : 0≤major N B i := by
  unfold major
  positivity

theorem major_small (a : 0≤N) (b : 0≤A) (l : 4*A≤B) (h : 1≤n) :
    major N A n ≤ major N B n/4 := by
  have v := pow_le_pow_left₀ (by positivity : 0≤4*A) l n
  rw [mul_pow] at v
  have e := (mul_le_mul_of_nonneg_right
    (show (4:ℝ)≤4^n by simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) h) (pow_nonneg b n)).trans v
  unfold major
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
    (Nat.cast_nonneg (α:=ℝ) n.factorial)) a]

theorem binom_bound (h : i≤n) : (n.choose i:ℝ)*(n-i).factorial ≤ n.factorial := by
  have b : n.choose i * (n-i).factorial ≤ n.factorial := by
    conv_rhs => rw [←Nat.choose_mul_factorial_mul_factorial h]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos i))
  exact_mod_cast b

theorem major_step (a : 0≤N) (b : 1≤L) (l : 16*L≤B) (p : 0≤k) (q : k≤2)
    (m : 1 ≤ i) (h : i≤n) :
    n.choose i * (k^i * (L * major N B (n-i))) ≤ (1/8)^i * major N B n := by
  have c : 0≤L := by linarith
  have r : 0≤B := by linarith
  have e : k^i * L ≤ (1/8)^i * B^i := by
    rw [←mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show L≤L^i by simpa only [pow_one] using pow_le_pow_right₀ b m) (pow_nonneg p i))
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  unfold major
  calc
    _ = ((n.choose i:ℝ)*(n-i).factorial) * (k^i*L) * B^(n-i)*N := by ring
    _ ≤ n.factorial * ((1/8)^i*B^i) * B^(n-i)*N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (binom_bound h) e (by positivity) (by positivity)) (by positivity)) a
    _ = (1/8)^i * (n.factorial * (B^i * B^(n-i))*N) := by ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le h]

theorem eighths (n : ℕ) : (∑ i ∈ Finset.range n, (1/8:ℝ)^(i+1)) ≤ 1/7 := by
  simp_rw [pow_succ]
  rw [←Finset.sum_mul]
  linarith [geom_sum_mul (1/8:ℝ) n,show 0≤(1/8:ℝ)^n by positivity]

end

/-! ## Sum all lower orders by two convergent geometric bounds -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}

theorem major_sum (a : 0≤N) (b : 1≤L) (l : 16*L≤B) (p : 0≤k) (q : k≤2) (n : ℕ) :
    (∑ i ∈ Finset.range n, n.choose (i+1) * (k^(i+1) *
      (L * major N B (n-(i+1))))) ≤ major N B n/7 := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (1/8)^(i+1) * major N B n := by
      refine Finset.sum_le_sum fun i e => major_step a b l p q (by omega) ?_
      exact Finset.mem_range.mp e
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      have r := major_nonneg a (show 0≤B by linarith) n
      linarith [mul_le_mul_of_nonneg_right (eighths n) r]

theorem interaction_bound (p : 0<d) (m : 0<μ) (a : 0≤N) (b : 1≤L)
    (l : 16*L≤B) (u : 0≤k) (v : k≤2) (A : Operator)
    (h : ∀ j<n, Input d μ (A (iteratedDeriv j y 0)) (2*(L*major N B j))) :
    Input d μ (interaction A k y n) (2*major N B n/7) := by
  have e : ∀ i ∈ Finset.range n, Input d μ
      (n.choose (i+1) • (k^(i+1) • A (iteratedDeriv (n-(i+1)) y 0)))
      (n.choose (i+1) * (k^(i+1) * (2*(L*major N B (n-(i+1)))))) := by
    intro i t
    have := Finset.mem_range.mp t
    exact ((h _ (by omega)).smul (pow_nonneg u _)).nat _
  apply (Input.sum (Finset.range n) e).mono p m
  have r := major_sum a b l u v n
  calc
    _ = 2 * ∑ i ∈ Finset.range n, (n.choose (i+1):ℝ) *
        (k^(i+1)*(L*major N B (n-(i+1)))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith

theorem feedback_pair (a : Params d w) (m : 0<μ) (e : μ^2=1+|w.im|)
    (h : Input d μ (system d w s) K) :
    Input d μ (linear d s) (2*(loss d*K)) ∧
    Input d μ (quadratic d s) (2*(loss d*K)) := by
  have c := a.estimate m e h
  refine ⟨linear_bound a.pos m c,(quadratic_bound a m c h).mono a.pos m ?_⟩
  linarith [le_mul_of_one_le_left h.pos a.loss_ge]

end

/-! ## Explicit bounds for the logarithmic derivatives of the true inverse -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}

theorem Params.bound_equation (a : Params d w) (m : 0<μ) (e : μ^2=1+|w.im|)
    (u : 0≤N) (b : 0≤A) (l : 4*A≤B) (r : 16*loss d≤B)
    (c : ContDiffAt ℝ ∞ z 0)
    (h : ∀ j≤n, Input d μ (iteratedDeriv j z 0) (major N A j)) :
    Input d μ (system d w (iteratedDeriv n (response d w z) 0)) (major N B n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [a.log_equation c]
    by_cases t : n=0
    · subst n
      simpa [interaction,major] using h 0 le_rfl
    have p (j : ℕ) (i : j<n) :=
      feedback_pair a m e (ih j i (fun k v => h k (v.trans i.le)))
    have q := interaction_bound (n:=n) a.pos m u a.loss_ge r
      (by norm_num : (0:ℝ)≤1) (by norm_num) (linear d) (fun j i => (p j i).1)
    have s := interaction_bound (n:=n) a.pos m u a.loss_ge r
      (by norm_num : (0:ℝ)≤2) le_rfl (quadratic d) (fun j i => (p j i).2)
    apply (((h n le_rfl).sub q).sub s).mono a.pos m
    linarith [major_small u b l (show 1≤n by omega),
      major_nonneg u (show 0≤B by linarith) n]

theorem Params.log_bound (a : Params d w) (m : 0<μ) (e : μ^2=1+|w.im|)
    (u : 0≤N) (b : 0≤A) (l : 4*A≤B) (r : 16*loss d≤B)
    (c : ContDiffAt ℝ ∞ z 0)
    (h : ∀ j≤n, Input d μ (iteratedDeriv j z 0) (major N A j)) :
    Output d μ (iteratedDeriv n (response d w z) 0) (major (loss d*N) B n) := by
  have p := a.estimate m e (a.bound_equation m e u b l r c h)
  exact p.mono (by unfold major; exact le_of_eq (by ring))

theorem Params.fixed_bound (a : Params d w) (m : 0<μ) (e : μ^2=1+|w.im|)
    (h : Input d μ f N) (n : ℕ) :
    Output d μ (iteratedDeriv n (fun t => inverse (path d t) w f) 0)
      (n.factorial*16^n*(loss d)^(n+1)*N) := by
  have b (j : ℕ) (_ : j≤n) : Input d μ (iteratedDeriv j (fun _ : ℝ => f) 0)
      (major N 0 j) := by
    cases j with
    | zero => simpa [major] using h
    | succ j =>
      simp only [iteratedDeriv_const,Nat.succ_ne_zero,if_false,major,pow_succ,mul_zero,zero_mul]
      exact ⟨le_rfl, fun i x => by change ‖(0:ℂ)‖ ≤ _; simp⟩
  apply (a.log_bound m e h.pos le_rfl (B:=16*loss d) (by linarith [a.loss_ge]) le_rfl
    contDiffAt_const b).mono
  unfold major
  rw [mul_pow,pow_succ]
  exact le_of_eq (by ring)

end

/-! ## Joint complex analyticity in operator norm and its frequency restriction -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}

theorem system_analytic (b : ℂ) (h : w≠0) :
    AnalyticAt ℂ (Function.uncurry system) (b,w) := by
  unfold Function.uncurry system
  simp only [pencil_affine]
  have v : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (b,w) := analyticAt_fst
  have u : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (b,w) := analyticAt_snd
  have r {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {y : ℂ × ℂ → ℂ} (a : AnalyticAt ℂ y (b,w)) (e : E) :
      AnalyticAt ℂ (fun p => y p • e) (b,w) :=
    ((ContinuousLinearMap.toSpanSingleton ℂ e).analyticAt _).comp a
  exact ((((analyticAt_const (v:=baseOp)).add (r v firstOp)).add
    (r (v.pow 2) secondOp)).add (r u freqOp)).add (r (u.inv h) reciprocalOp)

theorem Params.analytic (h : Params d w) :
    AnalyticAt ℂ (Function.uncurry inverse) (d,w) := by
  have b : ContDiffAt ℂ ω ContinuousLinearMap.inverse (system d w) :=
    h.invertible.contDiffAt_map_inverse
  exact (b.comp (f:=Function.uncurry system) (d,w)
    (system_analytic d h.freq_ne).contDiffAt).analyticAt

theorem Params.frequency (h : Params d w) :
    AnalyticAt ℂ (fun u => inverse d u) w :=
  h.analytic.comp (f:=fun u => ((d:ℂ),u)) (analyticAt_const.prod analyticAt_id)

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.major_step
#print axioms MigrationGeometry.Carrier.MovingDensity.eighths
#print axioms MigrationGeometry.Carrier.MovingDensity.major_sum
#print axioms MigrationGeometry.Carrier.MovingDensity.interaction_bound
#print axioms MigrationGeometry.Carrier.MovingDensity.feedback_pair
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.bound_equation
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.log_bound
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.fixed_bound
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.analytic
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.frequency
