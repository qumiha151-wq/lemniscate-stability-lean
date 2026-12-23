import Migration.Carrier.EvenHeat.PulseBalance

/-! # The cubic shift in (4.1) with an explicit second order relative error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace EvenHeat

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
open Pulse
namespace Background
variable (F : Family) {κ : ℝ}
open SlowHeat.Parameters

def normalized (N κ : ℝ) := N * shift F N (amplitude N κ) / amplitude N κ ^ 3

theorem fifth_dominates (n : 1≤N) (b : κ≤1/1000) :
    N^(-(1/200:ℝ)) ≤ amplitude N κ ^ 5 := by
  unfold amplitude
  rw [←rpow_mul_natCast (by linarith : 0≤N)]
  apply rpow_le_rpow_of_exponent_le n
  push_cast
  linarith

theorem sharp : ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 2≤N → 8≤N^(39/200:ℝ) →
    ∀ κ : ℝ, κ≤1/1000 → amplitude N κ ≤ F.ε →
      |normalized F N κ - F.A.m₀/12| ≤ C * amplitude N κ ^ 2 := by
  obtain ⟨C,c,e⟩ := shift_error F
  have d := Lift.meanCost_pos
  refine ⟨C+Lift.meanCost,by positivity,fun N n b κ a l => ?_⟩
  have p : 0<amplitude N κ := rpow_pos_of_pos (by linarith) _
  have z := e _ ((abs_of_pos p).trans_le l) _ n b
  rw [abs_of_pos p] at z
  have r := mul_le_mul_of_nonneg_left (fifth_dominates (by linarith : 1≤N) a) d.le
  rw [normalized,div_sub' (by positivity : amplitude N κ ^ 3 ≠ 0),abs_div,abs_of_pos (by positivity :
    0<amplitude N κ^3),div_le_iff₀ (by positivity)]
  linarith only [z,r]

theorem small (a : 0<κ) : ∀ᶠ N : ℝ in atTop, 2≤N ∧ 8≤N^(39/200:ℝ) ∧
    0<amplitude N κ ∧ amplitude N κ≤F.ε/2 := by
  have t : Tendsto (fun N => amplitude N κ) atTop (𝓝 0) := tendsto_rpow_neg_atTop a
  filter_upwards [Lift.eventually,t.eventually (ge_mem_nhds (half_pos F.good.pos))] with N n b
  exact ⟨n.1,n.2,rpow_pos_of_pos (by linarith [n.1]) _,b⟩

end Background

end

/-! ## Positive cubic gain including frequencies with variable exponents -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
open Pulse
namespace Background
variable (F : Family) {κ : ℝ}
open SlowHeat.Parameters

/-- The exponent may vary with the frequency, provided the amplitude tends to zero. -/
theorem shift_limit_along {ι : Type*} {L : Filter ι} {x r : ι → ℝ}
    (h : Tendsto x L atTop) (b : ∀ᶠ i in L, r i≤1/1000)
    (a : Tendsto (fun i => amplitude (x i) (r i)) L (𝓝 0)) :
    Tendsto (fun i => normalized F (x i) (r i)) L (𝓝 (F.A.m₀/12)) := by
  obtain ⟨C,_,e⟩ := sharp F
  have z : Tendsto (fun i => C * amplitude (x i) (r i) ^ 2) L (𝓝 0) := by
    simpa using (a.pow 2).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [h.eventually Lift.eventually,b,a.eventually (ge_mem_nhds F.good.pos)]
    with i n c p
  rw [Real.norm_eq_abs]
  exact e _ n.1 n.2 _ c p

theorem shift_limit (a : 0<κ) (b : κ≤1/1000) :
    Tendsto (fun N => normalized F N κ) atTop (𝓝 (F.A.m₀/12)) :=
  shift_limit_along F (x:=id) (r:=fun _ => κ) tendsto_id
    (Eventually.of_forall fun _ => b) (tendsto_rpow_neg_atTop a)

theorem shift_bounds (a : 0<κ) (b : κ≤1/1000) :
    ∀ᶠ N : ℝ in atTop,
      let l := amplitude N κ
      0 < l^3/N * (F.A.m₀/24) ∧
      l^3/N * (F.A.m₀/24) < shift F N l ∧ shift F N l < l^3/N * (F.A.m₀/8) := by
  have p := F.A.mean_pos
  have z := shift_limit F a b
  filter_upwards [z.eventually (lt_mem_nhds (show F.A.m₀/24 < F.A.m₀/12 by linarith)),
    z.eventually (gt_mem_nhds (show F.A.m₀/12 < F.A.m₀/8 by linarith)),
    small F a] with N h g s
  have c : 0<N := by linarith [s.1]
  have w := s.2.2.1
  have u := (lt_div_iff₀ (pow_pos w 3)).mp (show F.A.m₀/24 < normalized F N κ from h)
  have v := (div_lt_iff₀ (pow_pos w 3)).mp (show normalized F N κ < F.A.m₀/8 from g)
  dsimp only
  refine ⟨by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_lt_iff₀ c]
    linarith only [u]
  · rw [div_mul_eq_mul_div,lt_div_iff₀ c]
    linarith only [v]

end Background

end

/-! ## The cubic height dominates every constant multiple of the base thickness -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
open Pulse
namespace Background
variable (F : Family) {κ : ℝ}
open SlowHeat.Parameters

theorem base_relative (p : 0<N) (κ : ℝ) :
    base N κ = N^(-(κ/2)) * (amplitude N κ ^ 3 / N) := by
  unfold base amplitude
  calc
    _ = N^(-(κ/2)) * ((N^(-κ)) ^ 3 / N^(1:ℝ)) := by
      rw [←rpow_mul_natCast p.le,←rpow_sub p,←rpow_add p]
      push_cast
      ring_nf
    _ = _ := by rw [rpow_one]

theorem base_negligible (a : 0<κ) (b : κ≤1/1000) :
    Tendsto (fun N => base N κ / shift F N (amplitude N κ)) atTop (𝓝 0) := by
  have y := (tendsto_rpow_neg_atTop (half_pos a)).div (shift_limit F a b)
    (by have := F.A.mean_pos; positivity)
  rw [zero_div] at y
  apply y.congr'
  filter_upwards [small F a] with N n
  have p : 0<N := by linarith [n.1]
  change N^(-(κ/2)) / normalized F N κ = _
  rw [base_relative p,normalized,div_div_eq_mul_div]
  ring

theorem shift_dominates (a : 0<κ) (b : κ≤1/1000) (M : ℝ) :
    ∀ᶠ N : ℝ in atTop, M * base N κ < shift F N (amplitude N κ) := by
  have z := (base_negligible F a b).const_mul M
  rw [mul_zero] at z
  filter_upwards [z.eventually (gt_mem_nhds zero_lt_one),shift_bounds F a b] with N h v
  have c := v.1.trans v.2.1
  change M * (base N κ / shift F N (amplitude N κ)) < 1 at h
  rwa [←mul_div_assoc,div_lt_iff₀ c,one_mul] at h

end Background

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.Background.sharp
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.shift_limit_along
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.shift_limit
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.shift_bounds
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.base_negligible
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.shift_dominates
