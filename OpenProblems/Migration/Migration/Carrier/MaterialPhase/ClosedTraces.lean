import Migration.Carrier.MaterialPhase.InteriorSwitch

/-! # Closed spatial traces of the actual backgrounds and estimates for a corrected switch -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}

theorem closed_fast {w : ℝ → ℝ} {G : Pulse.Profile}
    (d : Pulse.Fast A.F.ε w G)
    (c : ∀ t≤0, Continuous (G A.l A.N t)) : Closed (G A.l A.N) := by
  obtain ⟨D,_,u⟩ := d 1
  let L := D * |A.l| * w A.N
  have a := u A.l A.window.pulse A.N A.window.large
  have n : A.N^2≠0 := pow_ne_zero _ A.window.pos.ne'
  have b (t s : ℝ) (i : t≤0) (j : s≤0) (q : ℝ) :
      ‖G A.l A.N s q - G A.l A.N t q‖ ≤ L * ‖A.N^2*s - A.N^2*t‖ := by
    have y := (a q).2 0 le_rfl
    rw [zero_div,exp_zero,mul_one] at y
    have p : 0≤L := (abs_nonneg _).trans y
    have z : ∀ r ∈ Iic (0:ℝ), ‖derivWithin (fun x => G A.l A.N (x/A.N^2) q)
        (Iic 0) r‖ ≤ L := by
      intro r k
      have e := (a q).2 r k
      rw [iteratedDerivWithin_one] at e
      rw [Real.norm_eq_abs]
      exact e.trans (mul_le_of_le_one_right p
        (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg k (by norm_num))))
    have h := (convex_Iic _).norm_image_sub_le_of_norm_derivWithin_le
      ((a q).1.differentiableOn (by simp)) z
      (show A.N^2*t ∈ Iic 0 from mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) i)
      (show A.N^2*s ∈ Iic 0 from mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) j)
    simpa only [mul_div_cancel_left₀ _ n] using h
  rintro ⟨t,q⟩ ht
  have l := (c t ht.1).comp (continuous_snd (X:=ℝ))
  let f (x : ℝ × ℝ) := L * ‖A.N^2*x.1 - A.N^2*t‖ +
    ‖G A.l A.N t x.2 - G A.l A.N t q‖
  have k : Continuous f :=
    (continuous_const.mul ((continuous_const.mul continuous_fst).sub continuous_const).norm).add
      (l.sub continuous_const).norm
  have v : f (t,q) = 0 := by simp [f]
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (v ▸ k.continuousAt.continuousWithinAt.tendsto : Tendsto f _ (𝓝 0))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  exact (norm_sub_le_norm_sub_add_norm_sub _ (G A.l A.N t x.2) _).trans
    (add_le_add_left (b t x.1 ht.1 hx.1 x.2) _)

end

/-! ## Closed second spatial derivatives of all four backgrounds from their estimates -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}

theorem Closed.add (c : Closed U) (d : Closed V) : Closed (fun t q => U t q + V t q) :=
  ContinuousOn.add c d

theorem Closed.scaled (c : Closed U) : Closed (fun t q => scale t * U t q) :=
  ContinuousOn.mul (show Continuous (fun w : ℝ × ℝ => scale w.1) by
    unfold scale
    fun_prop).continuousOn c

theorem slow_closed (A : Correction.Setup) (j : ℕ) : Closed (A.heat j) :=
  ContinuousOn.add (A.first_reg.continuous (Nat.zero_le A.J) j).continuousOn
    (A.other_reg.continuous (Nat.zero_le A.J) j).continuousOn

theorem band_slope (A : Correction.Setup) : Closed (A.S.Z A.e A.D) := by
  apply Continuous.continuousOn
  unfold Function.uncurry Band.Z Band.amp
  apply Continuous.add (by fun_prop)
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ => by fun_prop)

theorem band_bend (A : Correction.Setup) : Closed (A.S.Zq A.e A.D) := by
  apply Continuous.continuousOn
  unfold Function.uncurry Band.Zq Band.amp
  apply Continuous.sub (by fun_prop)
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ => by fun_prop)

structure Trace (v : Correction.Path) : Prop where
  height : Closed (fun t q => (v t q).Y)
  slope : Closed (fun t q => (v t q).Yq)
  bend : Closed (fun t q => (v t q).Yqq)

theorem Trace.full (d : Trace v) (A : Correction.Setup) : ClosedJets (Correction.total A v) := by
  have y := closed_fast (A:=A) A.F.fast_y (fun t _ =>
    (A.F.y_smooth A.gain A.large t).continuous)
  have z := closed_fast (A:=A) A.F.fast_z (fun t _ =>
    (A.F.z_smooth A.gain A.large t).continuous)
  have zq := closed_fast (A:=A) A.F.fast_zq (fun t _ =>
    (A.F.z_smooth A.gain A.large t).continuous_deriv (by simp))
  have c : Closed (A.S.U A.e A.D) := (A.S.U_smooth _ _).continuous.continuousOn
  exact ⟨(y.add ((slow_closed A 0).add c)).add d.height.scaled,
    (z.add ((slow_closed A 1).add (band_slope A))).add d.slope.scaled,
    (zq.add ((slow_closed A 2).add (band_bend A))).add d.bend.scaled⟩

end

/-! ## Recover the full terminal trace budget from the individual correction estimates -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}

/-- The two remaining estimates for the height, in addition to the weighted
slope and strain estimates. The second derivative is used only at the switch. -/
structure Rates (A : Correction.Setup) (v : Correction.Path) (C : ℝ) (p : ℕ) : Prop extends
    Weighted A v C p where
  height : ∀ t≤0, ∀ q, |(v t q).Y| ≤ Correction.low C p A.N A.κ
  bend : ∀ q, |(v 0 q).Yqq| ≤ high C p A.N A.κ

namespace Rates
variable (w : Rates A v C p)
include w

theorem bounded : ∃ K : ℝ, ∀ᶠ t in atBot, |(v t 0).Y| ≤ K :=
  ⟨_,(eventually_le_atBot 0).mono fun t b => w.height t b 0⟩

theorem end_budget (d : Trace v) (s : Solves A v) :
    Errors (endError v) C p A.N A.κ := by
  have y : deriv (endError v) = fun q => (v 0 q).Yq :=
    funext fun q => (s.slope _ le_rfl q).deriv
  have z : deriv (fun q => (v 0 q).Yq) = fun q => (v 0 q).Yqq :=
    funext fun q => (s.bend _ le_rfl q).deriv
  constructor
  · apply (contDiff_succ_iff_deriv (n:=1)).mpr
    refine ⟨fun x => (s.slope 0 le_rfl x).differentiableAt,by simp,?_⟩
    rw [y,contDiff_one_iff_deriv,z]
    exact ⟨fun x => (s.bend 0 le_rfl x).differentiableAt,d.bend.at_time le_rfl⟩
  · intro j a q
    interval_cases j
    · simpa only [iteratedDeriv_zero,endError,charge,if_pos (by decide : 0≤(1:ℕ))]
        using w.height 0 le_rfl q
    · simpa [charge,y] using w.slope 0 le_rfl q
    · rw [iteratedDeriv_succ,iteratedDeriv_one,y,z]
      exact w.bend q

end Rates

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.closed_fast
#print axioms MigrationGeometry.Carrier.MaterialPhase.Trace.full
#print axioms MigrationGeometry.Carrier.MaterialPhase.Rates.end_budget
#print axioms MigrationGeometry.Carrier.MaterialPhase.Rates.bounded
