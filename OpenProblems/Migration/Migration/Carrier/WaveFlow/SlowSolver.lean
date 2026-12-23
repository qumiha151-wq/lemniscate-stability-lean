import Migration.Carrier.WaveFlow.PairedGraphs

/-! # Analytic solution of the auxiliary first variation for small function-valued inputs -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Local inversion near zero forcing, with an analytic branch and uniform bound
for arbitrary Banach-valued data. -/
theorem response_map (G : E → F → F) (g : ContDiff ℝ ω (fun p : E × F => G p.1 p.2))
    (h : ∀ u, G 0 u = 0) :
    ∃ (U : E → F) (C : ℝ), 0<C ∧ U 0 = 0 ∧
      ∀ᶠ a in 𝓝 (0:E), ContDiffAt ℝ ω U a ∧ U a = G a (U a) ∧ ‖U a‖ ≤ C * ‖a‖ := by
  let L : E × F → F := fun p => p.2 - G p.1 p.2
  let R := ContinuousLinearMap.inr ℝ E F
  have d : ContDiffAt ℝ ω L (0,0) := (contDiff_snd.sub g).contDiffAt
  have z : (ω : ℕ∞ω) ≠ 0 := by simp
  have i : ((fderiv ℝ L (0,0)).comp R).IsInvertible := by
    have e : HasFDerivAt (L ∘ R) ((fderiv ℝ L (0,0)).comp R) 0 :=
      (d.hasStrictFDerivAt z).hasFDerivAt.comp 0 R.hasFDerivAt
    rw [show L ∘ R = fun x => x by
      funext x; simp only [L,R,Function.comp_apply,ContinuousLinearMap.inr_apply,h,sub_zero]] at e
    rw [e.unique (ContinuousLinearMap.id ℝ F).hasFDerivAt]
    exact ⟨ContinuousLinearEquiv.refl ℝ F,rfl⟩
  let U := d.implicitFunction z i
  have hu : U 0 = 0 := d.implicitFunction_apply_self z i
  have du : ContDiffAt ℝ ω U 0 := d.contDiffAt_implicitFunction z i
  obtain ⟨C,p,b⟩ := (du.differentiableAt (by simp)).isBigO_sub.exists_pos
  refine ⟨U,C,p,hu,?_⟩
  filter_upwards [du.eventually (by simp),d.eventually_apply_implicitFunction z i,
    b.bound] with x f k r
  exact ⟨f,sub_eq_zero.mp (k.trans (by simp [L,h])),by simpa only [hu,sub_zero] using r⟩

end

def divisor (p v d : Waves) := v - plusOne d (times p p)

theorem ratio :
    ∃ (D : Waves × Waves → Waves) (C : ℝ), 0<C ∧ D 0 = 0 ∧
      ∀ᶠ y in 𝓝 (0:Waves × Waves), ContDiffAt ℝ ω D y ∧
        D y = divisor y.1 y.2 (D y) ∧ ‖D y‖ ≤ C * ‖y‖ := by
  apply response_map (E:=Waves × Waves) (fun y d => divisor y.1 y.2 d)
  · exact contDiff_fst.snd.sub
      (plusOne_diff contDiff_snd (times_diff contDiff_fst.fst contDiff_fst.fst))
  intro u
  simp [divisor,plusOne]

theorem divisor_value (p v d : Waves) (e : d = divisor p v d) (t x : ℝ) :
    (1+view t x d) * (1+(view t x p)^2) = 1+view t x v := by
  have k := congrArg (view t x) e
  rw [divisor,map_sub,view_plusOne,view_times] at k
  linear_combination k

end Slow

end

/-! ## A bounded solution for the first variation in the height and flux variables -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary

/-- Nine input fields: the slope, its derivative, D-1, density gradient,
slow slope and its derivative, two algebraic sources and one mass source. -/
abbrev Input := Fin 9 → Waves
abbrev Correction := Waves × Waves × Waves

def fields (p q d w e m r s k : Waves) : Input := ![p,q,d,w,e,m,r,s,k]

abbrev fx (u : Correction) := Law.heat.lift 1 (by decide) u.1
abbrev fxx (u : Correction) := Law.heat.lift 2 le_rfl u.1
def dv (y : Input) (u : Correction) := density u.2.1 - Law.reverse.run (y 8)
def dw (y : Input) (u : Correction) :=
  gradient u.2.1 - Law.reverse.lift 1 (by decide) (y 8)
def dd (y : Input) (u : Correction) := dv y u + u.2.2
def dp (y : Input) (u : Correction) := fx u + y 4
def dq (y : Input) (u : Correction) := fxx u + y 5

def ratioChange (y : Input) (u : Correction) :=
  -(times (times (y 0) (y 0)) (dd y u)) -
    (2:ℝ) • plusOne (y 2) (times (y 0) (dp y u))

def heightChange (y : Input) (u : Correction) :=
  let T := plusOne (y 2)
  (T (T (fxx u + (2:ℝ) • y 5)) - fxx u) +
    (2:ℝ) • T (times (dd y u) (y 1)) - y 6

def fluxChange (y : Input) (u : Correction) :=
  let T := plusOne (y 2)
  let A := times (dd y u) (times (y 0) (y 1))
  let B := times (dp y u) (y 1) + times (y 0) (dq y u)
  (T (T (dw y u)) - dw y u) + (2:ℝ) • T (times (dd y u) (y 3)) -
    (6:ℝ) • T (T A) - (2:ℝ) • T (T (T B)) + y 7

def changeData (y : Input) (u : Correction) :=
  (heightChange y u,fluxChange y u,ratioChange y u)

theorem change_zero (u : Correction) : changeData 0 u = 0 := by
  simp [changeData,heightChange,fluxChange,ratioChange,plusOne_zero]

theorem change_smooth :
    ContDiff ℝ ω (fun v : Input × Correction => changeData v.1 v.2) := by
  have y (i : Fin 9) : ContDiff ℝ ω (fun v : Input × Correction => v.1 i) :=
    (contDiff_apply ℝ Waves i).comp contDiff_fst
  have f : ContDiff ℝ ω (fun v : Input × Correction => v.2.1) := contDiff_snd.fst
  have g : ContDiff ℝ ω (fun v : Input × Correction => v.2.2.1) := contDiff_snd.snd.fst
  have u : ContDiff ℝ ω (fun v : Input × Correction => v.2.2.2) := contDiff_snd.snd.snd
  have P := ((Law.heat.lift 1 (by decide)).contDiff.comp f).add (y 4)
  have Q := (Law.heat.lift 2 le_rfl).contDiff.comp f
  have D := (((density.contDiff.comp g).sub (Law.reverse.run.contDiff.comp (y 8))).add u)
  have W := (gradient.contDiff.comp g).sub
    ((Law.reverse.lift 1 (by decide)).contDiff.comp (y 8))
  have T {v : Input × Correction → Waves} (h : ContDiff ℝ ω v) := plusOne_diff (y 2) h
  have two := contDiff_const (𝕜:=ℝ) (E:=Input × Correction) (n:=ω) (c:=(2:ℝ))
  have A := times_diff D (times_diff (y 0) (y 1))
  have B := (times_diff P (y 1)).add (times_diff (y 0) (Q.add (y 5)))
  have R := (times_diff (times_diff (y 0) (y 0)) D).neg.sub
    (two.smul (T (times_diff (y 0) P)))
  have F := (((T (T (Q.add (two.smul (y 5))))).sub Q).add
    (two.smul (T (times_diff D (y 1))))).sub (y 6)
  have G := (((((T (T W)).sub W).add (two.smul (T (times_diff D (y 3))))).sub
    ((contDiff_const (c:=(6:ℝ))).smul (T (T A)))).sub (two.smul (T (T (T B))))).add (y 7)
  exact F.prodMk (G.prodMk R)

theorem solve_change :
    ∃ (U : Input → Correction) (C : ℝ), 0<C ∧ U 0 = 0 ∧
      ∀ᶠ y in 𝓝 (0:Input), ContDiffAt ℝ ω U y ∧ U y = changeData y (U y) ∧ ‖U y‖ ≤ C * ‖y‖ :=
  response_map changeData change_smooth change_zero

end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.response_map
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.ratio
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.divisor_value
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.solve_change
