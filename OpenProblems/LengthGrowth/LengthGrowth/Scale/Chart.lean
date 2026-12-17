import LengthGrowth.Scale.Limits

/-! A moving positive arclength coordinate and its inverse. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

/-- A positive speed of period one, extended continuously in time. -/
structure Chart (g : ℝ → ℝ → ℝ) : Prop where
  c : Joint g
  pos : ∀ t x, 0 < g t x
  per : ∀ t, Function.Periodic (g t) 1

def walk (g : ℝ → ℝ → ℝ) (t x : ℝ) := ∫ y in (0:ℝ)..x, g t y
def undo (g : ℝ → ℝ → ℝ) (t : ℝ) := Function.invFun (walk g t)

theorem cwalk {g : ℝ → ℝ → ℝ} (h : Joint g) : Joint (walk g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun z : ℝ × ℝ => g z.1)
    (h.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd

namespace Chart
variable {g : ℝ → ℝ → ℝ} (h : Chart g)

theorem zero (g : ℝ → ℝ → ℝ) (t : ℝ) : walk g t 0 = 0 :=
  intervalIntegral.integral_same
include h

theorem ds (t x : ℝ) : HasDerivAt (walk g t) (g t x) x :=
  intervalIntegral.integral_hasDerivAt_right ((right h.c t).intervalIntegrable ..)
    ((right h.c t).stronglyMeasurableAtFilter _ _) (right h.c t).continuousAt

theorem mono (t : ℝ) : StrictMono (walk g t) := strictMono_of_deriv_pos (fun x =>
  (h.ds t x).deriv.symm ▸ h.pos t x)

theorem length (t : ℝ) : 0 < walk g t 1 := by
  simpa only [zero] using h.mono t zero_lt_one

theorem lap (t x : ℝ) : walk g t (x+1) = walk g t x + walk g t 1 := by
  unfold walk
  rw [← intervalIntegral.integral_add_adjacent_intervals ((right h.c t).intervalIntegrable 0 x)
    ((right h.c t).intervalIntegrable x (x+1)), (h.per t).intervalIntegral_add_eq x 0,zero_add]

theorem onto (t : ℝ) : Function.Surjective (walk g t) := by
  intro s
  have u (n : ℕ) : walk g t n = n*walk g t 1 ∧ walk g t (-n) = -(n*walk g t 1) := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [Nat.cast_succ,h.lap,ih.1]
      have r := h.lap t (-(n+1))
      rw [show -((n:ℝ)+1)+1 = -n by ring,ih.2] at r
      constructor <;> linarith only [r]
  obtain ⟨n,hn⟩ := exists_nat_gt (|s|/walk g t 1)
  have b := abs_lt.mp ((div_lt_iff₀ (h.length t)).mp hn)
  have v : s ∈ Icc (walk g t (-n)) (walk g t n) := by
    rw [(u n).1,(u n).2]
    exact ⟨b.1.le,b.2.le⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (neg_le_self (by positivity : (0:ℝ) ≤ n))
    (right (cwalk h.c) t).continuousOn v
  exact ⟨x,hx⟩

theorem right_inv (t s : ℝ) : walk g t (undo g t s) = s :=
  Function.rightInverse_invFun (h.onto t) s
theorem left_inv (t x : ℝ) : undo g t (walk g t x) = x :=
  Function.leftInverse_invFun (h.mono t).injective x

theorem undo_lap (t s : ℝ) : undo g t (s+walk g t 1) = undo g t s+1 := by
  apply (h.mono t).injective
  rw [h.right_inv,h.lap,h.right_inv]

theorem cu : Joint (undo g) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    have v : walk g z.1 x < z.2 := by
      simpa only [h.right_inv] using h.mono z.1 hx
    filter_upwards [((left (cwalk h.c) x).comp continuous_fst).continuousAt.eventually_lt
      continuous_snd.continuousAt v] with y hy
    apply (h.mono y.1).lt_iff_lt.mp
    rw [h.right_inv]
    exact hy
  · intro x hx
    have v : z.2 < walk g z.1 x := by
      simpa only [h.right_inv] using h.mono z.1 hx
    filter_upwards [continuous_snd.continuousAt.eventually_lt
      ((left (cwalk h.c) x).comp continuous_fst).continuousAt v] with y hy
    apply (h.mono y.1).lt_iff_lt.mp
    rw [h.right_inv]
    exact hy

theorem du (t s : ℝ) : HasDerivAt (undo g t) (g t (undo g t s))⁻¹ s :=
  HasDerivAt.of_local_left_inverse (right h.cu t).continuousAt (h.ds t _)
    (h.pos _ _).ne' (Eventually.of_forall (h.right_inv t))

end Chart

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

theorem secant (g : ℝ → ℝ) (x y : ℝ) :
    (y-x) * (∫ z in (0:ℝ)..1, g ((y-x)*z+x)) = ∫ z in x..y, g z := by
  by_cases h : y-x = 0
  · rw [sub_eq_zero.mp h,sub_self,zero_mul,intervalIntegral.integral_same]
  rw [intervalIntegral.integral_comp_mul_add g h,mul_zero,zero_add,mul_one,
    sub_add_cancel,smul_eq_mul,mul_inv_cancel_left₀ h]

namespace Chart
variable {g w : ℝ → ℝ → ℝ} {S t : ℝ} (h : Chart g) (ht : t ∈ Ioo 0 S)
    (cw : Joint w) (d : ∀ u ∈ Ioo 0 S, ∀ x, HasDerivAt (fun v => g v x) (w u x) u)
include h ht cw d

theorem dt (x : ℝ) :
    HasDerivAt (fun u => walk g u x) (walk w t x) t :=
  param ht h.c cw d 0 x

theorem inverse_t (s : ℝ) :
    HasDerivAt (fun u => undo g u s) (-walk w t (undo g t s)/g t (undo g t s)) t := by
  let x := undo g t s
  let k := fun u => ∫ z in (0:ℝ)..1, g u ((undo g u s-x)*z+x)
  have ck : Continuous k :=
    c_int (f:=fun u z => g u ((undo g u s-x)*z+x)) (h.c.comp
      (continuous_fst.prodMk (((((left h.cu s).comp continuous_fst).sub
      continuous_const).mul continuous_snd).add continuous_const))) _ _
  have e : k t = g t x := by simp [k,x]
  have p : k t ≠ 0 := by rw [e]; exact (h.pos _ _).ne'
  have cp : ∀ᶠ u in 𝓝 t, k u ≠ 0 := ck.continuousAt.eventually_ne p
  have eq (u : ℝ) : (undo g u s-x)*k u = s - walk g u x := by
    unfold k
    rw [secant]
    have b := intervalIntegral.integral_add_adjacent_intervals
      ((right h.c u).intervalIntegrable (μ:=volume) 0 x) ((right h.c u).intervalIntegrable x (undo g u s))
    exact eq_sub_of_add_eq' (b.trans (h.right_inv u s))
  have u := (h.dt ht cw d x).const_sub s
  change HasDerivAt _ (-walk w t x / g t x) t
  rw [← e,hasDerivAt_iff_tendsto_slope]
  apply ((hasDerivAt_iff_tendsto_slope.mp u).div
    (ck.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) p).congr'
  filter_upwards [cp.filter_mono nhdsWithin_le_nhds] with r hr
  simp only [Pi.div_apply,slope_def_field,x,h.right_inv,sub_self,sub_zero]
  rw [← eq]
  rw [div_right_comm,mul_div_cancel_right₀ _ hr]

end Chart

end

end LengthGrowth.Scale
