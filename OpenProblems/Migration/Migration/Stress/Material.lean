import Migration.Stress.Interval

/-! Time differentiation in a moving arclength chart. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

abbrev Joint {E : Type*} [TopologicalSpace E] (f : ℝ → ℝ → E) :=
  Continuous (fun z : ℝ × ℝ => f z.1 z.2)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem param_pos {f df : ℝ → ℝ → E} {S t a b : ℝ}
    (ht : t ∈ Ioo 0 S) (cf : Joint f) (cd : Joint df)
    (d : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => f r q) (df u q) u)
    (hab : a ≤ b) :
    HasDerivAt (fun u => ∫ q in a..b, f u q) (∫ q in a..b, df t q) t := by
  have hf (u : ℝ) : Continuous (f u) := cf.comp (continuous_const.prodMk continuous_id)
  have hd (u : ℝ) : Continuous (df u) := cd.comp (continuous_const.prodMk continuous_id)
  let R := Icc (t/2) ((t+S)/2)
  have hn : R ∈ 𝓝 t := Icc_mem_nhds (by linarith only [ht.1]) (by linarith only [ht.2])
  have sub : R ⊆ Ioo 0 S := fun u hu =>
    ⟨lt_of_lt_of_le (half_pos ht.1) hu.1,lt_of_le_of_lt hu.2 (by linarith only [ht.2])⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (R ×ˢ Icc a b)).exists_bound_of_continuousOn cd.continuousOn
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc a b)) (F := f) (F' := df) (bound := fun _ => C) hn
    (Eventually.of_forall fun u => (hf u).aestronglyMeasurable) (hf t).integrableOn_Ioc
    (hd t).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq u hu =>
      hC (u,q) ⟨hu,hq.1.le,hq.2⟩) (continuous_const (y := C)).integrableOn_Ioc
    (ae_of_all _ fun q u hu => d u (sub hu) q)).2
  simp only [intervalIntegral.integral_of_le hab]
  exact h

theorem param {f df : ℝ → ℝ → E} {S t : ℝ}
    (ht : t ∈ Ioo 0 S) (cf : Joint f) (cd : Joint df)
    (d : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => f r q) (df u q) u) (a b : ℝ) :
    HasDerivAt (fun u => ∫ q in a..b, f u q) (∫ q in a..b, df t q) t := by
  rcases le_total a b with h|h
  · exact param_pos ht cf cd d h
  · have e : (fun u => ∫ q in a..b, f u q) = -(fun u => ∫ q in b..a, f u q) := by
      funext u
      exact intervalIntegral.integral_symm _ _
    rw [e,intervalIntegral.integral_symm]
    exact (param_pos ht cf cd d h).neg

variable [CompleteSpace E]

/-- Recover a mixed derivative from the derivative of the spatial
primitive. No commutation of partial derivatives is assumed. -/
theorem mixed_partial {X Xq Xt Xqt : ℝ → ℝ → E} {S t : ℝ} (ht : t ∈ Ioo 0 S)
    (cq : Joint Xq) (cqt : Joint Xqt)
    (dq : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (X u) (Xq u q) q)
    (dt : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => X r q) (Xt u q) u)
    (dqt : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => Xq r q) (Xqt u q) u)
    (q : ℝ) : HasDerivAt (Xt t) (Xqt t q) q := by
  have c1 (u : ℝ) : Continuous (Xq u) := cq.comp (continuous_const.prodMk continuous_id)
  have c2 : Continuous (Xqt t) := cqt.comp (continuous_const.prodMk continuous_id)
  have e : Xt t = fun y => (∫ v in (0:ℝ)..y, Xqt t v)+Xt t 0 := by
    funext y
    have b := param ht cq cqt dqt 0 y
    have d : HasDerivAt (fun u => X u y - X u 0) (∫ v in (0:ℝ)..y, Xqt t v) t := by
      apply b.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => dq u hu s) ((c1 u).intervalIntegrable ..)).symm
    have a := ((dt t ht y).sub (dt t ht 0)).unique d
    exact (sub_eq_iff_eq_add.mp a)
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (c2.intervalIntegrable ..)
    (c2.stronglyMeasurableAtFilter _ _) c2.continuousAt).add_const _

end

end

section

open Real MeasureTheory
open scoped Interval

/-- Follow equal-speed material labels rather than fixed arclength. -/
def mat {E : Type*} (L : ℝ → ℝ) (f : ℝ → ℝ → E) (t q : ℝ) := f t (q*L t)

theorem joint_mat {E : Type*} [TopologicalSpace E] {L : ℝ → ℝ} {f : ℝ → ℝ → E}
    (cl : Continuous L) (cf : Joint f) : Joint (mat L f) :=
  cf.comp (continuous_fst.prodMk (continuous_snd.mul (cl.comp continuous_fst)))

theorem c_period {L : ℝ → ℝ} {f : ℝ → ℝ → ℝ} (cl : Continuous L) (cf : Joint f) :
    Continuous (fun t => ∫ s in (0:ℝ)..L t, f t s) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f:=f) cf cl

theorem unit_period (L : ℝ) (f : ℝ → ℝ) :
    (∫ q in (0:ℝ)..1, L*f (q*L)) = ∫ s in (0:ℝ)..L, f s := by
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul,zero_mul,one_mul] using
    intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=1) f L

/-- A conservative balance law on a changing period. The hypotheses are
pointwise time derivatives, a spatial flux identity, and periodic traces. -/
theorem period_deriv {f ft : ℝ → ℝ → ℝ} {L Lt : ℝ → ℝ} {t S : ℝ}
    (ht : t ∈ Ioo 0 S) (cl : Continuous L) (cd : Continuous Lt)
    (cf : Joint f) (ct : Joint ft) (dl : ∀ u ∈ Ioo 0 S, HasDerivAt L (Lt u) u)
    (df : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => mat L f r q) (mat L ft u q) u)
    {g R r : ℝ → ℝ} (cg : Continuous g) (cr : Continuous r)
    (dp : ∀ s, HasDerivAt R (r s) s) (per : R (L t) = R 0)
    (law : ∀ s, Lt t*f t s + L t*ft t s = L t*(g s + r s)) :
    HasDerivAt (fun u => ∫ s in (0:ℝ)..L u, f u s) (∫ s in (0:ℝ)..L t, g s) t := by
  let H := fun u q => L u * mat L f u q
  let G := fun u q => Lt u * mat L f u q + L u * mat L ft u q
  have ch : Joint H := (cl.comp continuous_fst).mul (joint_mat cl cf)
  have cv : Joint G := ((cd.comp continuous_fst).mul (joint_mat cl cf)).add
    ((cl.comp continuous_fst).mul (joint_mat cl ct))
  have d : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun v => H v q) (G u q) u := by
    intro u hu q
    apply ((dl u hu).mul (df u hu q)).congr_deriv
    dsimp [G]
  have z := param ht ch cv d 0 1
  have a : (fun u => ∫ q in (0:ℝ)..1, H u q) = fun u => ∫ s in (0:ℝ)..L u, f u s :=
    funext fun u => unit_period _ _
  have b : G t = fun q => L t*((fun s => g s+r s) (q*L t)) := funext fun _ => law _
  rw [a,b,unit_period (L t) (fun s => g s+r s),intervalIntegral.integral_add (cg.intervalIntegrable ..)
    (cr.intervalIntegrable ..),intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => dp s) (cr.intervalIntegrable ..),per,sub_self,add_zero] at z
  exact z

end

end MigrationGeometry.Stress
