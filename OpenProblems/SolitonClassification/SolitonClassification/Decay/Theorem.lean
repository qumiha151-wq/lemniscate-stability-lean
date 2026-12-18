import SolitonClassification.Decay.Gap

/-! # Quantitative pitch decay and the zero-pitch limit for escaping families. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch ClosedSimilarity.Radius
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Decay

variable {a b L w δ : ℝ} {z : Orbit a b}

def S (c : ClosedUnitFrenetCurve) (s : ℝ) := (c.k s^2/2)^2+c.v s^2

theorem stress_sq (c : ClosedUnitFrenetCurve) (s : ℝ) : stress c s^2 = S c s :=
  Real.sq_sqrt (by positivity)

theorem on_curve (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀ s,c.positionForce s = -a*c.normalSupport s - b*c.tangentSupport s +
      vx*c.ty s - vy*c.tx s)
    (n : ¬∃ k, ∀ s, c.k s=k) : Estimates a b (S c) := by
  obtain ⟨y,h⟩ := c.exists_centered_profile_with_curvature a b vx vy law
  have v : y.v = c.v := funext fun s =>
    (show HasDerivAt c.k (y.v s) s by rw [←h];exact y.dk s).unique (c.dk s)
  have j := on_support y c.period_pos (by rw [h];exact n)
  rw [h,v] at j
  exact j

def C := K/lower^2
theorem C_pos : 0 < C := div_pos K_pos (sq_pos_of_pos lower_pos)

theorem distance_bound {r T : ℝ} (i : 0 < a) (j : 0 ≤ r) (v : lower*a*r ≤ T)
    (e : (|b|/a)^6*T^2 ≤ K*a) : (|b|/a)^6*a*r^2 ≤ C := by
  have h := lower_pos
  have f := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) v 2) (by positivity : 0 ≤ (|b|/a)^6)
  rw [C,le_div_iff₀ (sq_pos_of_pos h)]
  apply le_of_mul_le_mul_right _ i
  linarith

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

variable {a b L w δ : ℝ} {z : Orbit a b}

/-- Pitch at large stress and large distance from the similarity center.
For the second stress bound the factor δ^4 is a lower bound for the
ratio of squared stresses at any two points. -/
theorem pitch_decay (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀ s,c.positionForce s = -a*c.normalSupport s - b*c.tangentSupport s +
      vx*c.ty s - vy*c.tx s) (n : ¬∃ k, ∀ s, c.k s=k) :
    let r := squareRadius c (centerX a b vx vy) (centerY a b vx vy)
    let β := |b|/a
    0 < a ∧ 0 < K ∧ 0 < J ∧ 0 < C ∧
    (∀ s, β^6*stress c s^2 ≤ K*a) ∧
    (∀ δ, 0 < δ → (∀ x y, δ^4*stress c x^2 ≤ stress c y^2) →
      ∀ s, β^2*δ^6*stress c s^2 ≤ J*a) ∧
    (∀ s, β^6*a*(r s)^2 ≤ C) := by
  obtain ⟨p,x,t,r,_,l,_⟩ := geometric c a b vx vy law
  have e := on_curve c a b vx vy law n
  refine ⟨p,K_pos,J_pos,C_pos,fun s => ?_,fun δ d h s => ?_,fun s => ?_⟩
  · rw [stress_sq]
    exact e.1 s
  · simp only [stress_sq] at h ⊢
    exact e.2 δ d h s
  apply distance_bound (T:=stress c t) p (by unfold squareRadius;positivity)
  · exact (mul_le_mul_of_nonneg_left (r s) (mul_pos lower_pos p).le).trans l
  rw [stress_sq]
  exact e.1 t

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

variable {a b L w δ : ℝ} {z : Orbit a b}

/-- A dimensionless size. Stress and radius can be sampled at
different points on each curve. -/
def measureAt (c : ClosedUnitFrenetCurve) (a b vx vy s t : ℝ) :=
  stress c s^2/a+a*(squareRadius c (centerX a b vx vy) (centerY a b vx vy) t)^2

theorem total_bound (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀ s,c.positionForce s = -a*c.normalSupport s - b*c.tangentSupport s +
      vx*c.ty s - vy*c.tx s) (n : ¬∃ k, ∀ s, c.k s=k) (s t : ℝ) :
    (|b|/a)^6*measureAt c a b vx vy s t ≤ K+C := by
  obtain ⟨p,_,_,_,h,_,r⟩ := pitch_decay c a b vx vy law n
  have d := (div_le_iff₀ p).mpr (h s)
  unfold measureAt
  rw [mul_add,←mul_div_assoc]
  linarith [r t]

theorem decay_limit {ι : Type*} {f : Filter ι} {x y : ι → ℝ}
    (h : ∀ i, 0 ≤ x i) (k : ∀ i, (x i)^6*y i ≤ K+C)
    (e : Tendsto y f atTop) : Tendsto x f (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  filter_upwards [e.eventually (eventually_gt_atTop ((K+C)/ε^6))] with i m
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h i)]
  by_contra! l
  have a := (div_lt_iff₀ (pow_pos p 6)).mp m
  have b : 0 < y i := (div_pos (add_pos K_pos C_pos) (pow_pos p 6)).trans m
  linarith [k i,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le l 6) b.le]

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

variable {a b L w δ : ℝ} {z : Orbit a b}

/-- Any family of noncircular profiles escaping to infinity in scaled
stress or scaled radius has relative rotation tending to zero. -/
theorem escape {ι : Type*} {l : Filter ι} (c : ι → ClosedUnitFrenetCurve)
    (a b vx vy s t : ι → ℝ)
    (law : ∀ i x,(c i).positionForce x =
      -a i*(c i).normalSupport x-b i*(c i).tangentSupport x+
      vx i*(c i).ty x-vy i*(c i).tx x)
    (n : ∀ i, ¬∃ k, ∀ x,(c i).k x=k)
    (e : Tendsto (fun i => measureAt (c i) (a i) (b i) (vx i) (vy i) (s i) (t i))
      l atTop) :
    Tendsto (fun i => |b i|/a i) l (𝓝 0) := by
  apply decay_limit _ _ e
  · intro i
    have p := (geometric (c i) (a i) (b i) (vx i) (vy i) (law i)).1
    exact div_nonneg (abs_nonneg _) p.le
  exact fun i => total_bound (c i) (a i) (b i) (vx i) (vy i) (law i) (n i) (s i) (t i)

end ClosedSimilarity.Decay

#print axioms ClosedSimilarity.Decay.on_curve
#print axioms ClosedSimilarity.Decay.distance_bound
#print axioms ClosedSimilarity.Decay.pitch_decay
#print axioms ClosedSimilarity.Decay.total_bound
#print axioms ClosedSimilarity.Decay.decay_limit
#print axioms ClosedSimilarity.Decay.escape
