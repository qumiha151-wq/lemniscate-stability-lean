import Migration.Carrier.WeightedOval.EmbeddedMigration

/-! # Changing the height origin gives a quantitative lower bound for separation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MinimumHeight

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open MatchedFlow MaterialPhase
variable {n : ℕ} {F : Pulse.Family} {H : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}
open NormalFlow
open WeightedOval Modulation EvenHeat
variable {T t : ℝ}

def lower (γ : ℝ → ℂ) (c : ℝ) (x : ℝ) := γ x - (c:ℂ)*Complex.I

theorem slope (γ : ℝ → ℂ) (c : ℝ) : deriv (lower γ c) = deriv γ :=
  funext fun _ => deriv_sub_const _

theorem invariants (γ : ℝ → ℂ) (c : ℝ) :
    Flow.speed (lower γ c)=Flow.speed γ ∧ Flow.tangent (lower γ c)=Flow.tangent γ ∧
      Flow.curvature (lower γ c)=Flow.curvature γ := by
  have a : Flow.speed (lower γ c) = Flow.speed γ := by
    funext x
    rw [Flow.speed,Flow.speed,slope]
  have b : Flow.tangent (lower γ c) = Flow.tangent γ := by
    funext x
    rw [Flow.tangent,Flow.tangent,Flow.arcDerivative,Flow.arcDerivative,a,slope]
  have d : Flow.curvature (lower γ c) = Flow.curvature γ := by
    funext x
    rw [Flow.curvature,Flow.curvature,a,b]
  exact ⟨a,b,d⟩

theorem normal (γ : ℝ → ℂ) (c : ℝ) : defect (lower γ c) = defect γ := by
  obtain ⟨a,b,d⟩ := invariants γ c
  have e : Flow.curvatureGradient (lower γ c) = Flow.curvatureGradient γ := by
    funext x
    simp only [Flow.curvatureGradient,Flow.arcDerivative,a,d]
  funext x w
  simp only [defect,Flow.normal,Flow.force,Flow.curvatureSecond,
    Flow.arcDerivative,a,b,d,e]

theorem translate (h : Collar.Forward γ Z) (c : ℝ) :
    Collar.Forward (lower γ c) (fun t => lower (Z t) c) := by
  refine ⟨by rw [h.start],fun t x => by rw [lower,lower,h.cycle t x],
    h.smooth.sub contDiff_const,fun t a x => ?_,fun t a x => ?_⟩
  · rw [slope]
    exact h.immersed t a x
  rw [normalDefect,normal]
  change defect (Z t) x (deriv (fun s => Z s x-(c:ℂ)*Complex.I) t)=0
  rw [deriv_sub_const]
  exact h.free t a x

theorem data_shift (k : Height γ N f) (c : ℝ) :
    Height (lower γ c) N (fun x => f x-c/N) := by
  have b := k.pos
  have a : Shape (lower γ c) N :=
    ⟨b,fun x => by simp [lower,k.real],k.smooth.sub contDiff_const,
      fun x => by rw [slope]; exact k.regular x⟩
  refine ⟨a,?_,k.vertical.sub contDiff_const⟩
  · intro q
    rw [lower,Complex.sub_im,k.imag,mul_sub,mul_div_cancel₀ _ b.ne']
    simp

theorem shifted (h : Outline γ F C N δ T z f g) (v : 5*δ^37 < N*z-c) :
    Outline (lower γ c) F C N δ T (z-c/N) (fun x => f x-c/N) g := by
  refine ⟨h.limits,data_shift h.height c,?_,h.error,?_⟩
  · rwa [mul_sub,mul_div_cancel₀ _ h.height.pos.ne']
  intro q
  rw [h.trace q]
  ring

end

/-! ## The quantitative lower edge of the final image -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open MatchedFlow MaterialPhase
variable {n : ℕ} {F : Pulse.Family} {H : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}
open NormalFlow
open WeightedOval Modulation EvenHeat
variable {T t : ℝ}

/-- Test all lower horizontal lines instead of repeating the weighted
estimates with nonzero height thresholds. -/
theorem level (h : Outline γ F C n δ T z f g) (s : Supply C δ)
    (d : Collar.Forward γ Z) (q : ℝ) :
    (n:ℝ)*z-5*δ^37 ≤ (Z T q).im := by
  apply le_of_forall_lt
  intro a i
  have j := shifted h (c:=a) (by linarith only [i])
  have b := j.separation s (translate d a) q
  simpa only [lower,Complex.sub_im,Complex.mul_im,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_one,zero_mul,add_zero,sub_pos] using b

def bound (F : Pulse.Family) (κ N : ℝ) :=
  Background.normalized F N κ - 5*resolution N κ

theorem value (F : Pulse.Family) (p : 0<N) (κ : ℝ) :
    bound F κ N * amplitude N κ^3 =
    N*Background.shift F N (amplitude N κ)-5*resolution N κ^37 := by
  have a : 0 < amplitude N κ := by unfold amplitude; positivity
  rw [bound,Background.normalized,sub_mul,div_mul_cancel₀ _ (by positivity),
    amplitude_eq p]
  ring

theorem limit (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    Tendsto (bound F κ) atTop (𝓝 (F.A.m₀/12)) := by
  have h := (Background.shift_limit F a (by linarith only [b])).sub
    ((resolution_zero a).const_mul 5)
  rw [mul_zero,sub_zero] at h
  exact h

theorem lower_height (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n : ℕ in atTop, 0<bound F κ n ∧
      ∀ S H G Z, Start F κ n S H G Z → ∀ q,
        bound F κ n * amplitude n κ^3 ≤ (Z (horizon n κ) q).im := by
  obtain ⟨C,i,u⟩ := supply F
  have z := F.A.mean_pos
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (budget_eventually i a b),t.eventually (u κ a),
    t.eventually ((limit F a b).eventually_const_lt (by positivity : 0<F.A.m₀/12))]
    with n k s p
  refine ⟨p,fun _ _ _ _ h q => ?_⟩
  rw [value F k.large]
  exact level (outline h k) s h.motion q

end

end MinimumHeight

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MinimumHeight.invariants
#print axioms MigrationGeometry.Carrier.MinimumHeight.normal
#print axioms MigrationGeometry.Carrier.MinimumHeight.translate
#print axioms MigrationGeometry.Carrier.MinimumHeight.data_shift
#print axioms MigrationGeometry.Carrier.MinimumHeight.shifted
#print axioms MigrationGeometry.Carrier.MinimumHeight.level
#print axioms MigrationGeometry.Carrier.MinimumHeight.value
#print axioms MigrationGeometry.Carrier.MinimumHeight.limit
#print axioms MigrationGeometry.Carrier.MinimumHeight.lower_height
