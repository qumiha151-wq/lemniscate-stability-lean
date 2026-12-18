import SolitonClassification.HillReturn.Plane

/-! # Quantitative isolation and local classification at Bernoulli -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.HillReturn

namespace Physical
open Real
def modulus (y : Point) := √(2*y.2.1^2 + y.1^4)
def denom (y : Point) := modulus y + y.1^2
def polar (y : Point) := -Curve.root * arctan (Curve.root * y.2.1 / denom y)

theorem modulus_sq (y : Point) : modulus y ^ 2 = 2*y.2.1^2 + y.1^4 :=
  sq_sqrt (by positivity)

theorem denom_pos {y} (h : 0 < modulus y) : 0 < denom y :=
  add_pos_of_pos_of_nonneg h (sq_nonneg _)

theorem halfAngle (y : Point) :
    denom y ^ 2 + (Curve.root * y.2.1)^2 = 2 * modulus y * denom y := by
  rw [mul_pow,Curve.root_sq]
  unfold denom
  linear_combination -modulus_sq y

theorem polar_algebra (y : Point) (W : ℝ) (h : 0 < modulus y) :
    -Curve.root * (1 / (1+(Curve.root*y.2.1/denom y)^2) *
      ((Curve.root * (-y.1^3-W) * denom y -
        Curve.root*y.2.1 * (-2*y.2.1*W/modulus y + 2*y.1*y.2.1)) / denom y ^ 2)) =
    y.1 + y.1^2 * W / modulus y ^ 2 := by
  have d := denom_pos h
  have e : 1+(Curve.root*y.2.1/denom y)^2 = 2*modulus y/denom y := by
    rw [div_pow];field_simp
    linear_combination halfAngle y
  rw [e]
  field_simp
  rw [Curve.root_sq]
  unfold denom
  linear_combination 2*(W-y.1*modulus y) * modulus_sq y

variable {Z : ℝ → Point} {a : ℝ}

theorem law.dmod (z : law a Z) {s} (h : 0 < modulus (Z s)) :
    HasDerivAt (fun t => modulus (Z t)) (-2*(Z s).2.1*w a (Z s)/modulus (Z s)) s := by
  have e := (modulus_sq (Z s)) ▸ sq_pos_of_pos h
  have k := ((((z.dv s).pow 2).const_mul 2).add ((z.du s).pow 4)).sqrt e.ne'
  apply k.congr_deriv
  simp only [Pi.pow_apply,Pi.add_apply]
  change _ / (2 * modulus (Z s)) = _
  ring

/-- No smallness is required. Only simultaneous vanishing of u and v
is excluded, so the half-angle chart has no branch cut. -/
theorem law.polar_deriv (z : law a Z) {s} (h : 0 < modulus (Z s)) :
    HasDerivAt (fun t => polar (Z t))
      ((Z s).1 + (Z s).1^2 * w a (Z s) / modulus (Z s)^2) s := by
  have u := (z.dmod h).add ((z.du s).pow 2)
  have d := ((z.dv s).const_mul Curve.root).div u (denom_pos h).ne'
  apply (d.arctan.const_mul (-Curve.root)).congr_deriv
  simpa [Pi.pow_apply,denom] using polar_algebra (Z s) (w a (Z s)) h

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Physical
variable {a L : ℝ} {Z : ℝ → Point}

def surcharge (a : ℝ) (y : Point) := y.1^2 * w a y / modulus y ^ 2

/-- A turn identity on any regular support period, with arbitrary pitch. -/
theorem law.balance (z : law a Z) (p : Function.Periodic Z L) (s : ℝ)
    (h : ∀ t, 0 < modulus (Z t)) :
    opening Z s (s+L) = -(∫ t in s..(s+L), surcharge a (Z t)) := by
  have d (t : ℝ) :
      HasDerivAt (fun x => polar (Z x) - accumulated Z x) (surcharge a (Z t)) t := by
    apply ((z.polar_deriv (h t)).sub (z.accumulated_deriv t)).congr_deriv
    unfold surcharge
    ring
  have t : Continuous (fun x => surcharge a (Z x)) := by
    have c := z.cont
    have k : Continuous (fun x => modulus (Z x)) := by unfold modulus;fun_prop
    unfold surcharge w
    fun_prop (disch := intro x;exact pow_ne_zero _ (h x).ne')
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=s) (b:=s+L)
    (fun x _ => d x) (t.intervalIntegrable _ _)
  rw [p s] at k
  unfold opening
  linarith

theorem uniform_modulus {η : ℝ} {y : Point} (b : size y < η) (l : η ≤ 1/4) :
    1/2 ≤ modulus y ∧ y.1^2 ≤ modulus y := by
  have v := (abs_lt.mp (small b).2.2).1
  unfold h at v
  have u := modulus_sq y
  have q : 0 ≤ modulus y := Real.sqrt_nonneg _
  constructor
  · nlinarith
  · nlinarith [sq_nonneg y.2.1]

theorem surcharge_bound {η : ℝ} {y : Point} (b : size y < η) (l : η ≤ 1/4) :
    |surcharge 0 y| ≤ 5/2 * η := by
  have s := (size_nonneg y).trans b.le
  obtain ⟨u,v⟩ := uniform_modulus b l
  have p : 0 < modulus y := by linarith
  have a : |w 0 y| ≤ 5/4*η := by
    rw [w,zero_mul,add_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5/4)]
    exact mul_le_mul_of_nonneg_left (small b).1.le (by norm_num)
  rw [surcharge,abs_div,abs_mul,abs_of_nonneg (sq_nonneg y.1),
    abs_of_nonneg (sq_nonneg (modulus y)),div_le_iff₀ (sq_pos_of_pos p)]
  apply (mul_le_mul v a (abs_nonneg _) p.le).trans
  linear_combination (5/2)*η*modulus y * u

theorem turn_bound {η : ℝ} (z : law 0 Z) (p : Function.Periodic Z L)
    (h : inside η Z) (l : η ≤ 1/4) (s : ℝ) (b : 0 ≤ L) :
    |opening Z s (s+L)| ≤ (5/2*η)*L := by
  have u (t) : 0 < modulus (Z t) := lt_of_lt_of_le (by norm_num) (uniform_modulus (h t) l).1
  rw [z.balance p s u,abs_neg]
  have c := intervalIntegral.norm_integral_le_of_norm_le_const (a:=s) (b:=s+L)
    (f:=fun t => surcharge 0 (Z t)) (fun t _ => show ‖surcharge 0 (Z t)‖ ≤ 5/2 * η from
      surcharge_bound (h t) l)
  simpa only [Real.norm_eq_abs,add_sub_cancel_left,abs_of_nonneg b] using c

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Curve
open Physical Real

def bernoulli (c : Curve) : Prop :=
  ∃ s a : ℝ, ∀ x, c.position (s+x) = rotate a ((draw lemniscate 0).position x)

variable {η L s t b : ℝ} {c : Curve}

theorem quantized (h : c.Profile 0) (p : Passage c.support s t)
    (l : 0 < L) (k : Function.Periodic c.position L)
    (a : alpha c.support s t ≠ 0) :
    2*π ≤ amplitude * |opening c.support s (s+L)| := by
  obtain ⟨n,e,m,w⟩ := (h.period_iff p l.le).mp k
  have u : 0 < (n:ℝ) := pos_of_mul_pos_left (e ▸ l) p.span_pos.le
  have v : m ≠ 0 := by
    intro j
    rw [j,Int.cast_zero,zero_mul] at w
    exact mul_ne_zero u.ne' a w.symm
  have d : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs v
  rw [e,p.multiple_turn h.original,←abs_of_pos amplitude_pos,←abs_mul,
    show amplitude * (n*(2*opening c.support s t)) = n*alpha c.support s t by unfold alpha;ring,
    ←w,abs_mul,abs_of_pos (mul_pos two_pos pi_pos)]
  exact le_mul_of_one_le_left (mul_pos two_pos pi_pos).le d

theorem separation (z : classified η) (e : 0 < η) (u : η ≤ 1/4)
    (h : c.Profile b) (v : inside η c.support) (l : 0 < L)
    (k : Function.Periodic c.position L) :
    b = 0 ∧ (bernoulli c ∨ 2*π ≤ 5/2*amplitude*η*L) := by
  obtain ⟨j,s,t,d⟩ := exhaust z h v
  subst b
  refine ⟨rfl,?_⟩
  by_cases a : alpha c.support s t = 0
  · exact Or.inl ⟨s,(standard_zero z e h d.passage v a).2⟩
  right
  have q := turn_bound h.original (h.state_period k).2.2 v u s l.le
  apply (quantized h d.passage l k a).trans
  exact (mul_le_mul_of_nonneg_left q amplitude_pos.le).trans_eq (by ring)

theorem capped {H : ℝ} (p : 0 < H) :
    ∃ r > 0, ∀ ⦃b c L⦄, Curve.Profile c b → inside r c.support → 0 < L → L ≤ H →
      Function.Periodic c.position L → b = 0 ∧ bernoulli c := by
  obtain ⟨η,e,z⟩ := rigidity
  have g := amplitude_pos
  let r := min η (min (1/4) (π/(5/2*amplitude*H)))
  have a : 0 < r := by unfold r;positivity
  have i : r ≤ η := min_le_left _ _
  have j : r ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have w : r ≤ π/(5/2*amplitude*H) := (min_le_right _ _).trans (min_le_right _ _)
  have u : classified r :=
    ⟨fun _ _ h v => z.1 h (fun x => (v x).trans_le i),
     fun _ _ _ _ _ _ h v m k t q b =>
       z.2 h (fun x => (v x).trans_le i) m k (fun x => (t x).trans_le i) q b⟩
  refine ⟨r,a,?_⟩
  intro b c L h v l y k
  obtain ⟨d,f⟩ := separation u a j h v l k
  refine ⟨d,f.resolve_right ?_⟩
  have t := (le_div_iff₀ (by positivity : 0 < 5/2*amplitude*H)).mp w
  linarith [mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 5/2*amplitude*r),pi_pos]

end Curve

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Physical Real

/-- A uniform local classification, in ordinary arclength. Every hypothesis
on a curve is a Frenet identity, the centered normal equation or a bound
on the three intrinsic support errors. Neither periodicity nor symmetry nor
smallness of angular velocity needs to be imposed. -/
theorem local_classification :
    ∃ η > 0, η ≤ 1/4 ∧
    (∀ ⦃b : ℝ⦄ ⦃c : Curve⦄, c.Profile b → inside η c.support →
      b = 0 ∧ ∃ s t, Curve.Circuit c s t) ∧
    (∀ ⦃c f : Curve⦄ ⦃s t u v : ℝ⦄, c.Profile 0 → f.Profile 0 →
      inside η c.support → inside η f.support →
      Passage c.support s t → Passage f.support u v →
      Curve.alpha c.support s t = Curve.alpha f.support u v →
      t-s=v-u ∧ ∃ a, ∀ x, c.position (s+x) = Curve.rotate a (f.position (u+x))) ∧
    (∀ᶠ β : ℝ in 𝓝 0, ∃! c, Curve.member η β c) ∧
    (Curve.member η 0 (Curve.draw lemniscate 0) ∧
      ∀ c, Curve.member η 0 c → c = Curve.draw lemniscate 0) ∧
    (∀ ⦃c : Curve⦄ ⦃b L : ℝ⦄, c.Profile b → inside η c.support → 0 < L →
      Function.Periodic c.position L → b = 0 ∧
      (Curve.bernoulli c ∨ 2*π ≤ 5/2*Curve.amplitude*η*L)) := by
  obtain ⟨δ,p,k⟩ := rigidity
  let η := min δ (1/4)
  have u : 0 < η := lt_min p (by norm_num)
  have l : η ≤ 1/4 := min_le_right _ _
  have i : η ≤ δ := min_le_left _ _
  have z : classified η :=
    ⟨fun _ _ h v => k.1 h (fun x => (v x).trans_le i),
     fun _ _ _ _ _ _ h v m e t q b =>
       k.2 h (fun x => (v x).trans_le i) m e (fun x => (t x).trans_le i) q b⟩
  exact ⟨η,u,l,fun _ _ => Curve.exhaust z,fun _ _ _ _ _ _ => Curve.congruent z,
    Curve.realization u z,Curve.zero_based u z,fun _ _ _ => Curve.separation z u l⟩

end ClosedSimilarity.HillReturn

#print axioms ClosedSimilarity.HillReturn.Physical.law.polar_deriv
#print axioms ClosedSimilarity.HillReturn.Physical.law.balance
#print axioms ClosedSimilarity.HillReturn.Physical.turn_bound
#print axioms ClosedSimilarity.HillReturn.Curve.separation
#print axioms ClosedSimilarity.HillReturn.Curve.capped
#print axioms ClosedSimilarity.HillReturn.local_classification
#print axioms ClosedSimilarity.HillReturn.Curve.capped
#print axioms ClosedSimilarity.HillReturn.Curve.Profile.period_iff
