import LengthGrowth.LongChords.MarkedEnvelope

/-! # Squared error convergence against arbitrary continuous marked tests -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks



variable {G : TestFn} {H₄ H₅ : PhasePoint → ℝ}

/-- A positive comparison in either direction. -/
def difference (forward : Bool) (a x y : ℝ) :=
  if forward then x-a*y else y-a*x

theorem diff_int {μ : Measure ℝ} (fwd : Bool) (a : ℝ) (i : Integrable f μ)
    (j : Integrable g μ) :
    Integrable (fun t => difference fwd a (f t) (g t)) μ ∧
      (∫ t,difference fwd a (f t) (g t) ∂μ)=difference fwd a (∫ t,f t ∂μ) (∫ t,g t ∂μ) := by
  cases fwd
  · refine ⟨j.sub (i.const_mul a),?_⟩
    simp only [difference,Bool.false_eq_true,↓reduceIte,integral_sub j (i.const_mul a),
      integral_const_mul]
  refine ⟨i.sub (j.const_mul a),?_⟩
  simp only [difference,↓reduceIte,integral_sub i (j.const_mul a),integral_const_mul]

def coeff (r B : ℝ) := (1+r)*(1+1/r)*B

theorem chained {j k u v : ℝ} (p : Compare x y z) (l : Compare j k u)
    (b : z≤B*a) (c : u≤B*v) (r : 0<δ) :
    x-(1+δ)^2*j≤(1+δ)*(y-1*k) + coeff δ B*a + coeff δ B*v := by
  have h := (p.enlarge b).upper δ r
  have i := (l.enlarge c).lower δ r
  have e := mul_nonneg (by positivity : 0≤δ*(1+1/δ)) (p.gap.trans b)
  unfold coeff
  linarith only [h,mul_le_mul_of_nonneg_left i (by positivity : 0≤1+δ),e]

theorem chain_pair {j k u v : ℝ} (p : Compare x y z) (l : Compare j k u)
    (b : z≤B*a) (c : u≤B*v) (r : 0<δ) (fwd : Bool) :
    difference fwd ((1+δ)^2) x j ≤
      (1+δ)*difference fwd 1 y k + coeff δ B*a + coeff δ B*v := by
  cases fwd
  · simp only [difference,Bool.false_eq_true,↓reduceIte]
    linarith only [chained l p c b r]
  exact chained p l b c r

theorem weak_proxy (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (h : Continuous G)
    (k : Cut T τ χ) (q : Probe) (fwd : Bool) (a : ℝ) :
    let R := fun n t => a*difference fwd 1 (approxTest u₁ χ G q n t)
      (approxTarget χ G τ m₁ Y₁ Y₂ q t)
    (∀ n,Integrable (R n) clockVol) ∧ ∀ S : Set ℝ,MeasurableSet S →
      Tendsto (fun n => ∫ t in S,R n t ∂clockVol) atTop (𝓝 0) := by
  intro R
  have d := weak v₁ (proxy_ct k.ct h q)
  have p (n) : Integrable (approxTest u₁ χ G q n) clockVol :=
    (((sample_ct u₁ (proxy_ct k.ct h q) n).mul (weights_ct ps n)).intervalIntegrable 0 1).1
  have i : Integrable (approxTarget χ G τ m₁ Y₁ Y₂ q) clockVol := d.1
  refine ⟨fun n => (diff_int fwd 1 (p n) i).1.const_mul a,?_⟩
  intro S s
  let Z := ∫ t in S,approxTarget χ G τ m₁ Y₁ Y₂ q t ∂clockVol
  have w : Tendsto (fun n => ∫ t in S,approxTest u₁ χ G q n t ∂clockVol) atTop (𝓝 Z) := d.2 S s
  have l : Continuous (fun x => a*difference fwd 1 x Z) := by
    cases fwd
    · exact continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
    exact continuous_const.mul (continuous_id.sub (continuous_const.mul continuous_const))
  have t := (l.tendsto Z).comp w
  have e : a*difference fwd 1 Z Z=0 := by simp [difference]
  rw [e] at t
  apply t.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [R,Function.comp_apply]
  rw [integral_const_mul,(diff_int fwd 1 (p n).integrableOn i.integrableOn).2]

end Marks

end Balance
end Material
end Recovery

end

/-! ## Integral comparison against every smooth probe -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks



variable {G : TestFn} {H₄ H₅ : PhasePoint → ℝ}

def excess (u₁ : Batch ps c C) (χ : ℝ → ℝ) (G : TestFn) (τ m₁ : ℝ → ℝ)
    (Y₁ Y₂ : ℝ → ℝ → ℝ) (fwd : Bool) (r : ℝ) (n : ℕ) (t : ℝ) :=
  difference fwd ((1+r)^2) (tested u₁ χ G n t) (target χ G τ m₁ Y₁ Y₂ t)

theorem excess_ceiling (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (h : Continuous G) (k : Cut T τ χ) (q : Probe) (fwd : Bool) (r : 0<δ)
    (p : 0<B) (b : ∀ t∈Icc (0:ℝ) 1,χ t≤B) {η : ℝ} (z : 0<η) :
    ∃ A : ℝ,∀ K : ℝ,A≤K → 0≤K →
      Ceiling clockVol (excess u₁ χ G τ m₁ Y₁ Y₂ fwd δ)
        (q.margin T (2*coeff δ B) K η τ m₁ Y₁ Y₂) := by
  let D := coeff δ B
  have dp : 0<D := by unfold D coeff; positivity
  obtain ⟨A,a⟩ := margin_controls v₁ q z
  obtain ⟨E,e⟩ := q.estimate v₁ dp z
  refine ⟨max A E,?_⟩
  intro K i j
  have o := a K ((le_max_left _ _).trans i) j
  have m := e K ((le_max_right _ _).trans i) j
  let V := q.margin T D K η τ m₁ Y₁ Y₂
  have l : q.margin T (2*coeff δ B) K η τ m₁ Y₁ Y₂ = fun t => 2*V t := by
    funext t
    simp only [V,D,Probe.margin,mul_assoc]
  rw [l]
  let R := fun n t => (1+δ)*difference fwd 1 (approxTest u₁ χ G q n t)
    (approxTarget χ G τ m₁ Y₁ Y₂ q t)
  obtain ⟨ri,ru⟩ := weak_proxy v₁ h k q fwd (1+δ)
  have g := target_int v₁ d h k
  have f (n) : Integrable (tested u₁ χ G n) clockVol :=
    ((test_ct u₁ k.ct h n).intervalIntegrable 0 1).1
  have y (n) : Integrable (excess u₁ χ G τ m₁ Y₁ Y₂ fwd δ n) clockVol :=
    (diff_int fwd _ (f n) g).1
  have c (n) : ∀ᵐ t ∂clockVol,excess u₁ χ G τ m₁ Y₁ Y₂ fwd δ n t ≤
      R n t + D*q.error u₁ n t + V t := by
    filter_upwards [all_times v₁ d h k,o,raw_gap_nonneg v₁ d,ae_restrict_mem measurableSet_Ioc]
      with t w u v₀ it
    have a₁ := finite_compare u₁ h k.pos q n t
    have a₂ := w.1 q
    have r₁ : 0≤q.error u₁ n t := by
      unfold Probe.error
      dsimp only
      apply mul_nonneg _ ((ps n).speed_bounds (trim t)).1
      exact integral_nonneg fun x => mul_nonneg ((movingFrame u₁ first n t).pg' x).le (sq_nonneg _)
    have z₁ := mul_le_mul_of_nonneg_right (b _ (trim_mem t)) r₁
    have z₂ := mul_le_mul_of_nonneg_right (b _ (Ioc_subset_Icc_self it)) (v₀ q)
    have u₀ : D*gap T τ m₁ Y₁ Y₂ q t ≤ V t := by
      rw [Probe.margin,one_mul] at u
      exact mul_le_mul_of_nonneg_left u dp.le
    exact (chain_pair a₁ a₂ z₁ z₂ r fwd).trans (add_le_add_right u₀ _)
  refine ⟨y,m.dst.const_mul 2,?_⟩
  intro S s ε u
  filter_upwards [(ru S s).eventually_lt_const (half_pos u),
    m.bound S s _ (half_pos u)] with n w r₀
  have j₁ : Integrable (R n) clockVol := ri n
  have j₂ : Integrable V clockVol := m.dst
  have q₀ := integral_mono_ae ((y n).integrableOn (s:=S))
    (((j₁.add (m.src n)).add j₂).integrableOn) (ae_restrict_of_ae (c n))
  erw [integral_add (j₁.add (m.src n)).integrableOn j₂.integrableOn,
    integral_add j₁.integrableOn (m.src n).integrableOn] at q₀
  rw [integral_const_mul]
  change (∫ t in S,R n t ∂clockVol)<ε/2 at w
  change (∫ t in S,D*q.error u₁ n t ∂clockVol) ≤ (∫ t in S,V t ∂clockVol) + ε/2 at r₀
  linarith only [q₀,w,r₀]

end Marks

end Balance
end Material
end Recovery

end

/-! ## The squared distance from every continuous marked test -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks



variable {G : TestFn} {H₄ H₅ : PhasePoint → ℝ}

theorem squeeze_differences {a : ℕ → ℝ}
    (h : ∀ fwd : Bool,∀ r : ℝ,0<r → ∀ ε : ℝ,0<ε →
      ∀ᶠ n in atTop,difference fwd ((1+r)^2) (a n) b<ε) :
    Tendsto a atTop (𝓝 b) := by
  apply tendsto_order.mpr
  constructor
  · intro z e
    obtain ⟨j,l⟩ := ((shrink z).eventually_lt_const e).exists
    have p := step_pos j
    have r : 0<(1+stepSize j)^2 := by positivity
    filter_upwards [h false _ p _ (sub_pos.mpr l)] with n u
    exact (mul_lt_mul_iff_right₀ r).mp (sub_lt_sub_iff_left _ |>.mp u)
  intro z e
  obtain ⟨j,l⟩ := ((shrink b).eventually_lt_const e).exists
  filter_upwards [h true _ (step_pos j) _ (sub_pos.mpr l)] with n u
  exact (sub_lt_sub_iff_right _).mp u

theorem square_inside (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (h : Continuous G) (k : Cut T τ χ) :
    Tendsto (fun n => ∫ t in inside T τ,tested u₁ χ G n t ∂clockVol)
      atTop (𝓝 (∫ t in inside T τ,target χ G τ m₁ Y₁ Y₂ t ∂clockVol)) := by
  obtain ⟨B,p,b⟩ := k.cap
  apply squeeze_differences
  intro fwd r u ε l
  have e := Probe.tight (b₁:=excess u₁ χ G τ m₁ Y₁ Y₂ fwd r)
    v₁ d (D:=2*coeff r B) (by unfold coeff; positivity)
    (fun q _ y => excess_ceiling v₁ d h k q fwd u p b y) l
  filter_upwards [e] with n i
  have v : Integrable (tested u₁ χ G n) clockVol :=
    ((test_ct u₁ k.ct h n).intervalIntegrable 0 1).1
  rw [←(diff_int fwd ((1+r)^2) v.integrableOn (target_int v₁ d h k).integrableOn).2]
  exact i

theorem localize {G₀ : Set ℝ} (s : MeasurableSet G₀) (i : ∀ t∈Icc (0:ℝ) 1,t∉G₀ → f t=0) :
    (∫ t in G₀,f t ∂clockVol)=∫ t,f t ∂clockVol := by
  rw [←integral_indicator s]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t j
  by_cases b : t∈G₀
  · exact indicator_of_mem b _
  rw [indicator_of_notMem b,i t (Ioc_subset_Icc_self j) b]

/-- Marked square convergence on the original sequence. The limiting integral uses
the uniform time law on the orbit and the projected force given by the two optima. -/
theorem marked_square (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (h : Continuous G) (k : Cut T τ χ) :
    Tendsto (fun n => ∫ t,tested u₁ χ G n t ∂clockVol)
      atTop (𝓝 (∫ t,target χ G τ m₁ Y₁ Y₂ t ∂clockVol)) := by
  have m := inside_set v₁.clock
  have e (t) (i : t∈Icc (0:ℝ) 1) (l : t∉inside T τ) : χ t=0 :=
    by_contra fun z => l (k.loc t i z)
  have u := square_inside v₁ d h k
  rw [localize (f:=target χ G τ m₁ Y₁ Y₂) m (fun t i l => by
    simp only [target,e t i l,zero_mul])] at u
  apply u.congr'
  exact Eventually.of_forall fun n =>
    localize (f:=tested u₁ χ G n) m (fun t i l => by
      simp only [tested,trim_eq i,e t i l,zero_mul])

end Marks

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.chain_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.weak_proxy
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.excess_ceiling
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.marked_square
