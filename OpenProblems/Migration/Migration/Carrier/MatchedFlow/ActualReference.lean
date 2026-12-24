import Migration.Carrier.TurnDivision.OriginalRegularity
import Migration.Carrier.MaterialPhase.OrdinaryPassage

/-! # From an arbitrary pulse to a matched phase and ordinary elastic motion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MatchedFlow

section
open ChartRegularity TurnDivision ChartRecovery
open MaterialPhase MaterialPhase.Chart NormalFlow Collar
open SlowHeat SlowHeat.Parameters
variable {Φ : Correction.Fields} {F : Pulse.Family} {κ τ N : ℝ} {n : ℕ}
variable {A : Correction.Setup} {s : ℝ → MovingDensity.State}

theorem actual_solution (w : Prepared 2 A s) (h : Seed (Correction.total A (path s))) :
    Solution A (path s) 8 1 :=
  ⟨w.real.solves,w.size,ChartRegularity.trace w.regular,
   fun t _ => quotient_cont s t,fun t _ => slot_period s t .b,
   smooth_height h,smooth_strain h⟩

/-- One and the same trajectory shrinks in the past and reaches the prescribed
terminal model. Its scaled terminal curve starts an ordinary elastic flow. -/
theorem paired (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ S : Band, S.m=count n ∧
      ∃ Φ : Correction.Fields, Interior Φ ∧
        (∀ τ<0, Shrinking (flow Φ τ) 0) ∧
        (∀ t≤0, EvenHeat.Background.Embedded (Φ.y t) (base n κ)) ∧
        ∀ᶠ τ in 𝓝[<] (0:ℝ), ∃ G Z, Correction.Target F S n κ (Φ.y τ) G ∧
          Forward (zoom n (pos Φ τ)) Z ∧ Passage Φ τ n Z := by
  filter_upwards [constructed F a b,reference_from_solution F a b (by norm_num : (0:ℝ)≤8) 1]
    with n u v e
  obtain ⟨A,f,r,k,d,s,w,h,_⟩ := u e
  have y := actual_solution w h
  refine ⟨A.S,d,_,y.regular.interior w.real.safe,
    fun _ p => y.regular.shrinking w.real.safe p,?_,v e A f r k d (path s) y⟩
  intro t l
  have j := w.real.safe.embedded w.real.solves l
  rwa [Correction.Setup.e,r,k] at j

end

/-! ## Smoothness and the exact coordinates of the scaled initial slice -/

section
open ChartRegularity TurnDivision ChartRecovery
open MaterialPhase MaterialPhase.Chart NormalFlow Collar
open SlowHeat SlowHeat.Parameters
variable {Φ : Correction.Fields} {F : Pulse.Family} {κ τ N : ℝ} {n : ℕ}
variable {A : Correction.Setup} {s : ℝ → MovingDensity.State}
open EvenHeat EvenHeat.Background
variable {S : Band} {H G : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}

theorem smooth_ripple (F : Pulse.Family) (N l : ℝ) :
    ContDiff ℝ ∞ (ripple F N l) := by
  have d := F.A.shape_smooth
  unfold ripple WaveFlow.initialShape
  fun_prop

theorem smooth_remainder (h : Window F N κ) (u : ContDiff ℝ ∞ H)
    (s : Correction.Target F S N κ H G) : ContDiff ℝ ∞ G := by
  let l := amplitude N κ
  have r : ContDiff ℝ ∞ (S.U (base N κ) (Parameters.peak N) 0) :=
    (S.U_smooth (base N κ) (Parameters.peak N)).comp (f:=fun q : ℝ => ((0:ℝ),q)) (contDiff_const.prodMk contDiff_id)
  have k := (((((contDiff_const (c:=shift F N l)).add
    ((F.gain_smooth h.gain).div_const (2*N))).add (smooth_ripple F N l)).add
    (lift_regular h.large h.lift).smooth).add r)
  convert u.sub k using 1
  funext q
  dsimp only [l]
  rw [s.trace q]
  ring

/-- Initial data for the ordinary evolution. No phase variables occur here. -/
structure Start (F : Pulse.Family) (κ : ℝ) (n : ℕ) (S : Band)
    (H G : ℝ → ℝ) (Z : ℝ → ℝ → ℂ) : Prop where
  even : Even n
  size : S.m=count n
  range : Window F n κ
  height : ContDiff ℝ ∞ H
  remainder : ContDiff ℝ ∞ G
  embedded : Embedded H (base n κ)
  shape : Correction.Target F S n κ H G
  motion : Forward (zoom n (oval H)) Z

theorem Start.real (p : Start F κ n S H G Z) (q : ℝ) :
    (Z 0 q).re = (n:ℝ)*cos q := by
  rw [p.motion.start]
  simp [zoom,oval,-Complex.ofReal_cos]

theorem Start.imag (p : Start F κ n S H G Z) (q : ℝ) :
    (Z 0 q).im = (n:ℝ)*H q := by
  rw [p.motion.start]
  simp [zoom,oval,-Complex.ofReal_cos]

end

/-! ## Reduction to a height inequality for ordinary free elastic flow -/

section
open ChartRegularity TurnDivision ChartRecovery
open MaterialPhase MaterialPhase.Chart NormalFlow Collar
open SlowHeat SlowHeat.Parameters
variable {Φ : Correction.Fields} {F : Pulse.Family} {κ τ N : ℝ} {n : ℕ}
variable {A : Correction.Setup} {s : ℝ → MovingDensity.State}
open EvenHeat EvenHeat.Background
variable {S : Band} {H G : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}

/-- At every sufficiently large even frequency there are such data, and
positive height on this ordinary evolution gives the exact switch. -/
theorem matched (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ S H G Z, Start F κ n S H G Z ∧
        ∀ T : ℝ, 0<T → (∀ q, 0<(Z T q).im) →
          ∃ Y W, Switch Complex.I 0 Y W (T/(n:ℝ)^4) := by
  have u : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [paired F a b,u.eventually (eventually_window F a b)] with n w l e
  obtain ⟨S,d,Φ,p,_,g,r⟩ := w e
  obtain ⟨τ,k,G,Z,y,v,s⟩ := (eventually_mem_nhdsWithin.and r).exists
  have i := p.height.angle (show τ<0 from k)
  refine ⟨S,Φ.y τ,G,Z,⟨e,d,l,i,smooth_remainder l i y,
    g τ (le_of_lt k),y,v⟩,?_⟩
  intro T t m
  exact ⟨flow Φ τ,s T t m⟩

def Rises (Z : ℝ → ℝ → ℂ) := ∃ T : ℝ, 0<T ∧ ∀ q, 0<(Z T q).im

def AtFrequency (F : Pulse.Family) (κ : ℝ) (n : ℕ) :=
  ∀ S H G Z, Start F κ n S H G Z → Rises Z

/-- It suffices to have the ordinary estimate along an unbounded even subsequence. -/
theorem switch_of_rise (a : 0<κ) (b : κ≤1/10000)
    (v : ∃ᶠ n in atTop, Even n ∧ AtFrequency F κ n) :
    ∃ Y W T, Switch Complex.I 0 Y W T := by
  obtain ⟨n,⟨e,u⟩,h⟩ := (v.and_eventually (matched F a b)).exists
  obtain ⟨S,H,G,Z,s,k⟩ := h e
  obtain ⟨T,t,p⟩ := u S H G Z s
  obtain ⟨Y,W,z⟩ := k T t p
  exact ⟨Y,W,_,z⟩

theorem gap_of_rise (a : 0<κ) (b : κ≤1/10000)
    (v : ∃ᶠ n in atTop, Even n ∧ AtFrequency F κ n)
    {L : ℝ} (l : 0<L) (R : ℝ) :
    ∃ T γ, Gap.Evolution Gap.freeSpeed T γ ∧ Gap.Embedded (γ 0) ∧
      Repeat.length (γ 0) = L ∧ R < Gap.gap (-Complex.I) (γ 0) (γ T) ∧
      ∀ x, 0 < (γ 0 x).im ∧ (γ T x).im < 0 := by
  obtain ⟨_,_,_,w⟩ := switch_of_rise a b v
  exact w.unbounded l R

end

end MatchedFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MatchedFlow.actual_solution
#print axioms MigrationGeometry.Carrier.MatchedFlow.paired
#print axioms MigrationGeometry.Carrier.MatchedFlow.smooth_ripple
#print axioms MigrationGeometry.Carrier.MatchedFlow.smooth_remainder
#print axioms MigrationGeometry.Carrier.MatchedFlow.Start.real
#print axioms MigrationGeometry.Carrier.MatchedFlow.Start.imag
#print axioms MigrationGeometry.Carrier.MatchedFlow.matched
#print axioms MigrationGeometry.Carrier.MatchedFlow.switch_of_rise
#print axioms MigrationGeometry.Carrier.MatchedFlow.gap_of_rise
