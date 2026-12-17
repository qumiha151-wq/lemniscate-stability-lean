import LengthGrowth.Scale.Window

/-! Convolution on the lift, differentiation and skew symmetry. -/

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

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem param_all {f df : ℝ → ℝ → G} {t a b : ℝ}
    (cf : Joint f) (cd : Joint df)
    (d : ∀ u q, HasDerivAt (fun r => f r q) (df u q) u)
    (hab : a ≤ b) :
    HasDerivAt (fun u => ∫ q in a..b, f u q) (∫ q in a..b, df t q) t := by
  have hf (u : ℝ) : Continuous (f u) := cf.comp (continuous_const.prodMk continuous_id)
  have hd (u : ℝ) : Continuous (df u) := cd.comp (continuous_const.prodMk continuous_id)
  let R := Icc (t-1) (t+1)
  have hn : R ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (R ×ˢ Icc a b)).exists_bound_of_continuousOn cd.continuousOn
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc a b)) (F := f) (F' := df) (bound := fun _ => C) hn
    (Eventually.of_forall fun u => (hf u).aestronglyMeasurable) (hf t).integrableOn_Ioc
    (hd t).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq u hu =>
      hC (u,q) ⟨hu,hq.1.le,hq.2⟩) (continuous_const (y := C)).integrableOn_Ioc
    (ae_of_all _ fun q u _ => d u q)).2
  simp only [intervalIntegral.integral_of_le hab]
  exact h

def avg (w : ℝ → ℝ) (f : ℝ → G) (x : ℝ) := ∫ u in (-1:ℝ)..1, w u • f (x-u)

theorem ave_one (f : ℝ → ℝ) (x : ℝ) : ave f 1 x = avg ρ f x := by
  simp only [ave,avg,one_mul,smul_eq_mul]

theorem load_one (f : ℝ → ℝ) (x : ℝ) : load f 1 x = avg ρ f x := by
  rw [load,one_pow,one_mul,ave_one]

theorem vol_one (f : ℝ → ℝ) (x : ℝ) : vol f 1 x = ∫ u in (-1:ℝ)..1, f (x-u) := by
  simp only [vol,one_mul]

variable {w : ℝ → ℝ} {f g : ℝ → G}

theorem avg_cont (cw : Continuous w) (cf : Continuous f) : Continuous (avg w f) :=
  c_int (f:=fun x u => w u • f (x-u))
    ((cw.comp continuous_snd).smul (cf.comp (continuous_fst.sub continuous_snd))) _ _

theorem avg_joint {f : ℝ → ℝ → G} (cw : Continuous w) (cf : Joint f) :
    Joint (fun t => avg w (f t)) :=
  c_joint (f:=fun t x u => w u • f t (x-u)) ((cw.comp continuous_snd).smul
    (cf.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub continuous_snd)))) _ _

theorem avg_periodic {L : ℝ} (pf : Function.Periodic f L) (w : ℝ → ℝ) :
    Function.Periodic (avg w f) L := by
  intro x
  apply intervalIntegral.integral_congr
  intro u _
  dsimp
  rw [add_sub_right_comm,pf]

theorem avg_time {f g : ℝ → ℝ → G} {S t : ℝ} (ht : t ∈ Ioo 0 S)
    (cw : Continuous w) (cf : Joint f) (cg : Joint g)
    (d : ∀ t ∈ Ioo 0 S, ∀ x, HasDerivAt (fun u => f u x) (g t x) t) (x : ℝ) :
    HasDerivAt (fun u => avg w (f u) x) (avg w (g t) x) t := by
  apply param (f:=fun t u => w u • f t (x-u)) (df:=fun t u => w u • g t (x-u)) ht
  · exact (cw.comp continuous_snd).smul (cf.comp (continuous_fst.prodMk
      (continuous_const.sub continuous_snd)))
  · exact (cw.comp continuous_snd).smul (cg.comp (continuous_fst.prodMk
      (continuous_const.sub continuous_snd)))
  · exact fun s hs u => (d s hs _).const_smul _

theorem avg_int (cw : Continuous w) (cf : Continuous f) (x : ℝ) :
    IntervalIntegrable (fun u => w u • f (x-u)) volume (-1:ℝ) 1 :=
  (cw.smul (cf.comp (continuous_const.sub continuous_id))).intervalIntegrable ..

theorem avg_add (cw : Continuous w) (cf : Continuous f) (cg : Continuous g) (x : ℝ) :
    avg w (fun y => f y+g y) x = avg w f x + avg w g x := by
  simp only [avg,smul_add]
  exact intervalIntegral.integral_add (avg_int cw cf x) (avg_int cw cg x)

theorem avg_sub (cw : Continuous w) (cf : Continuous f) (cg : Continuous g) (x : ℝ) :
    avg w (fun y => f y-g y) x = avg w f x - avg w g x := by
  simp only [avg,smul_sub]
  exact intervalIntegral.integral_sub (avg_int cw cf x) (avg_int cw cg x)

theorem avg_smul (c : ℝ) (w : ℝ → ℝ) (f : ℝ → G) (x : ℝ) :
    avg w (fun y => c • f y) x = c • avg w f x := by
  unfold avg
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro u _
  exact smul_comm ..

theorem avg_const [CompleteSpace G] (v : G) (x : ℝ) :
    avg ρ (fun _ => v) x = v := by rw [avg,intervalIntegral.integral_smul_const,mass,one_smul]

theorem avg_map [CompleteSpace G] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (cw : Continuous w) (cf : Continuous f) (L : G →L[ℝ] H) (x : ℝ) :
    avg w (fun y => L (f y)) x = L (avg w f x) := by
  rw [avg,avg,← L.intervalIntegral_comp_comm (avg_int cw cf x)]
  simp only [map_smul]

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [CompleteSpace G]

structure Kernel (w v : ℝ → ℝ) : Prop where
  c : Continuous w
  next : Continuous v
  d : ∀ x, HasDerivAt w (v x) x
  lo : w (-1) = 0
  hi : w 1 = 0

theorem kρ : Kernel ρ ρ₁ := ⟨cρ,cρ₁,dρ,by norm_num [ρ],by norm_num [ρ]⟩
theorem kρ₁ : Kernel ρ₁ ρ₂ := ⟨cρ₁,cρ₂,dρ₁,by norm_num [ρ₁],by norm_num [ρ₁]⟩
theorem kρ₂ : Kernel ρ₂ ρ₃ := ⟨cρ₂,cρ₃,dρ₂,by norm_num [ρ₂],by norm_num [ρ₂]⟩

omit [CompleteSpace G] in
theorem avg_direct {w : ℝ → ℝ} {f g : ℝ → G} (cw : Continuous w)
    (cf : Continuous f) (cg : Continuous g) (d : ∀ y, HasDerivAt f (g y) y) (x : ℝ) :
    HasDerivAt (avg w f) (avg w g x) x := by
  apply param_all (f:=fun y u => w u • f (y-u)) (df:=fun y u => w u • g (y-u))
  · exact (cw.comp continuous_snd).smul (cf.comp (continuous_fst.sub continuous_snd))
  · exact (cw.comp continuous_snd).smul (cg.comp (continuous_fst.sub continuous_snd))
  · intro y u
    exact ((d (y-u)).comp_sub_const y u).const_smul _
  · norm_num

namespace Kernel
variable {w v : ℝ → ℝ} {f g : ℝ → G} (k : Kernel w v)
include k

theorem parts (cf : Continuous f) (cg : Continuous g)
    (d : ∀ y, HasDerivAt f (g y) y) (x : ℝ) :
    avg w g x = avg v f x := by
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (a:=(-1:ℝ)) (b:=1) (v:=fun u => f (x-u)) (v':=fun u => -g (x-u))
    k.c.continuousOn (cf.comp (continuous_const.sub continuous_id)).continuousOn
    (fun y _ => k.d y) (fun y _ => (d (x-y)).comp_const_sub x)
    (k.next.intervalIntegrable ..)
    ((cg.comp (continuous_const.sub continuous_id)).neg.intervalIntegrable ..)
  simp only [k.hi,k.lo,zero_smul,sub_zero,zero_sub,smul_neg,intervalIntegral.integral_neg,
    neg_inj] at h
  exact h

theorem diff (cf : Continuous f) (x : ℝ) : HasDerivAt (avg w f) (avg v f x) x := by
  let F := fun y => ∫ s in (0:ℝ)..y, f s
  have d (y : ℝ) : HasDerivAt F (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable ..)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  have c : Continuous F := continuous_iff_continuousAt.mpr fun y => (d y).continuousAt
  rw [show avg w f = avg v F from funext (k.parts c cf d)]
  exact avg_direct k.next c cf d x

end Kernel

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace V]

theorem avg_inner {f : ℝ → V} {w : ℝ → ℝ} (cw : Continuous w) (cf : Continuous f)
    (u : V) (x : ℝ) :
    avg w (fun y => ⟪u,f y⟫) x = ⟪u,avg w f x⟫ :=
  avg_map cw cf (innerSL ℝ u) x

theorem avg_biv {f : ℝ → V} {w : ℝ → ℝ} (cw : Continuous w) (cf : Continuous f)
    (u : V) (x : ℝ) :
    avg w (fun y => biv u (f y)) x = biv u (avg w f x) :=
  avg_map cw cf (biv u) x

theorem avg_apply {f : ℝ → Op V} {w : ℝ → ℝ} (cw : Continuous w) (cf : Continuous f)
    (u : V) (x : ℝ) :
    avg w (fun y => f y u) x = avg w f x u :=
  avg_map cw cf (ContinuousLinearMap.apply ℝ V u) x

theorem avg_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (w : ℝ → ℝ) (f : ℝ → G) (x : ℝ) : avg w (fun y => -f y) x = -avg w f x := by
  simp only [avg,smul_neg,intervalIntegral.integral_neg]

theorem avg_anti {f : ℝ → Op V} {w : ℝ → ℝ} (cw : Continuous w) (cf : Continuous f)
    (a : ∀ s, Anti (f s)) (x : ℝ) : Anti (avg w f x) := by
  intro z t
  have c (v : V) : Continuous (fun y => f y v) := cf.clm_apply continuous_const
  rw [real_inner_comm t (avg w f x z),real_inner_comm z (avg w f x t),
    ← avg_apply cw cf,← avg_apply cw cf,← avg_inner cw (c _),← avg_inner cw (c _),
    ← avg_neg]
  congr 1
  funext s
  rw [real_inner_comm (f s z) t,real_inner_comm (f s t) z,a s z t]

end

end LengthGrowth.Scale
