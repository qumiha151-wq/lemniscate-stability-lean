import LengthGrowth.Scale.Kernel

/-! Comparing shifted averages with localized integrals on a periodic lift. -/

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

namespace Choice
variable {a b δ ε : ℝ} {e : ℝ → ℝ} (h : Choice a b δ ε) (ce : Continuous e)
    (ne : ∀ x, 0 ≤ e x) {r : ℝ} (hr : 0 < r)
include h ce ne hr

theorem inside {x : ℝ} (sm : load e r x ≤ δ)
    {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    cut a (box e (edge b r u) (x-r*u)) = 1 := by
  obtain ⟨hl,_,p⟩ := edge_bounds hr h.b0 h.b1 hu
  have m := core_bound ce ne (x:=x) (y:=x-r*u) hr hl
    (by linarith only [abs_le.mpr hu] : 0 ≤ (1-|u|)/2) (by simpa using p)
  apply cut_lo h.a0
  apply le_trans _ h.small
  have z := mul_le_mul_of_nonneg_left (m.trans sm) (mul_nonneg (by norm_num) h.b0.le : 0 ≤ 32*b)
  unfold box
  unfold edge finer at z ⊢
  linarith only [z]

theorem outside {x : ℝ} (big : ε ≤ load e r x)
    {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    cut a (box e (2*r) (x-r*u)) = 0 := by
  have w := box_mono ce ne hr.le (R:=2*r) (x:=x) (y:=x-r*u)
    (by nlinarith only [hr,hu.1]) (by nlinarith only [hr,hu.2])
  apply cut_hi
  linarith only [big,h.large,w,load_box ce ne r x]

theorem ordered (x : ℝ) {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    cut a (box e (2*r) x) ≤ cut a (box e (edge b r u) x) := by
  obtain ⟨l,j,_⟩ := edge_bounds hr h.b0 h.b1 hu
  have q := j.trans (mul_le_of_le_one_left (by positivity) (by linarith only [h.b1]))
  exact cut_mono h.a0 (box_mono ce ne l (by linarith) (by linarith))

theorem center {x : ℝ} (sm : load e r x ≤ δ)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : cut a (box e (finer b (2*r) u) x) = 1 := by
  have d := h.inside ce ne hr sm (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  simp only [edge,finer,mul_zero,sub_zero,abs_zero,one_pow,mul_one] at d
  have p := h.b0
  have l : 0 ≤ finer b (2*r) u := by unfold finer; positivity
  have j : finer b (2*r) u ≤ b*(2*r) :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu.1 hu.2)
  exact le_antisymm (cut01 h.a0 _).2 (d ▸ cut_mono h.a0 (box_mono ce ne l
    (x:=x) (y:=x) (R:=b*(2*r)) (by linarith) (by linarith)))
end Choice

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

def fine (e f : ℝ → ℝ) (a b r x : ℝ) :=
  ∫ u in (-1:ℝ)..1, part e f a (edge b r u) (x-r*u)

def side (e f : ℝ → ℝ) (a b r x : ℝ) :=
  ∫ u in (0:ℝ)..1, part e f a (finer b (2*r) u) x

def base (e f : ℝ → ℝ) (a r x : ℝ) :=
  vol (part e f a (2*r)) r x

def core (e f : ℝ → ℝ) (a r x : ℝ) :=
  ave (part e f a (2*r)) r x

theorem c_edge (b r : ℝ) : Continuous (edge b r) :=
  (finer_cont ..).comp (continuous_const.sub continuous_id.abs)

variable {e f : ℝ → ℝ} {L : ℝ} (ce : Continuous e) (cf : Continuous f)

theorem c_vol {g : ℝ → ℝ} (cg : Continuous g) (r : ℝ) : Continuous (vol g r) :=
  c_int (f:=fun x u => g (x-r*u))
    (cg.comp (continuous_fst.sub (continuous_const.mul continuous_snd))) _ _

theorem c_ave {g : ℝ → ℝ} (cg : Continuous g) (r : ℝ) : Continuous (ave g r) :=
  c_int (f:=fun x u => ρ u * g (x-r*u))
    ((cρ.comp continuous_snd).mul
      (cg.comp (continuous_fst.sub (continuous_const.mul continuous_snd)))) _ _

theorem translate {g : ℝ → ℝ} (pg : Function.Periodic g L) (z : ℝ) :
    (∫ x in (0:ℝ)..L, g (x-z)) = ∫ y in (0:ℝ)..L, g y := by
  rw [intervalIntegral.integral_comp_sub_right]
  simpa only [zero_sub,zero_add,add_zero,sub_eq_neg_add] using pg.intervalIntegral_add_eq (-z) 0

theorem total_vol {g : ℝ → ℝ} (cg : Continuous g) (pg : Function.Periodic g L)
    (hl : 0 ≤ L) (r : ℝ) :
    (∫ x in (0:ℝ)..L, vol g r x) = 2 * ∫ x in (0:ℝ)..L, g x := by
  rw [show vol g r = (fun x => ∫ u in (-1:ℝ)..1, g (x-r*u)) by rfl,
    rectangle (f:=fun x u => g (x-r*u))
      (cg.comp (continuous_fst.sub (continuous_const.mul continuous_snd))) hl (by norm_num)]
  simp only [translate pg,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem total_ave {g : ℝ → ℝ} (cg : Continuous g) (pg : Function.Periodic g L)
    (hl : 0 ≤ L) (r : ℝ) :
    (∫ x in (0:ℝ)..L, ave g r x) = ∫ x in (0:ℝ)..L, g x := by
  unfold ave
  rw [rectangle (f:=fun x u => ρ u * g (x-r*u))
    ((cρ.comp continuous_snd).mul
      (cg.comp (continuous_fst.sub (continuous_const.mul continuous_snd)))) hl (by norm_num)]
  simp only [intervalIntegral.integral_const_mul,translate pg]
  rw [intervalIntegral.integral_mul_const,mass,one_mul]

theorem edge_integral {P : ℝ → ℝ} (cp : Continuous P) (b r : ℝ) :
    (∫ u in (-1:ℝ)..1, P (edge b r u)) = 2 * layer b (2*r) P := by
  let g := fun u => P (edge b r u)
  have c : Continuous g := cp.comp (c_edge b r)
  have a : (∫ u in (0:ℝ)..1, g u) = layer b (2*r) P := by
    have z := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
      (fun w => P (finer b (2*r) w)) 1
    rw [sub_self,sub_zero] at z
    apply Eq.trans _ z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    dsimp [g,edge]
    rw [abs_of_nonneg hu.1]
  have d : (∫ u in (-1:ℝ)..0, g u) = layer b (2*r) P := by
    have z := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=1) g
    rw [neg_zero] at z
    rw [← z]
    simpa only [g,edge,abs_neg] using a
  change (∫ u in (-1:ℝ)..1, g u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (-1) 0) (c.intervalIntegrable 0 1),a,d]
  ring

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {e f : ℝ → ℝ} {L : ℝ} (ce : Continuous e) (cf : Continuous f)
include ce cf

theorem joint_fine (a b r : ℝ) :
    Joint (fun x u => part e f a (edge b r u) (x-r*u)) :=
  (c_part ce cf a).comp (((c_edge b r).comp continuous_snd).prodMk
    (continuous_fst.sub (continuous_const.mul continuous_snd)))

theorem joint_side (a b r : ℝ) :
    Joint (fun x u => part e f a (finer b (2*r) u) x) :=
  (c_part ce cf a).comp (((finer_cont ..).comp continuous_snd).prodMk continuous_fst)

theorem c_fine (a b r : ℝ) : Continuous (fine e f a b r) :=
  c_int (f:=fun x u => part e f a (edge b r u) (x-r*u)) (joint_fine ce cf a b r) _ _

theorem c_side (a b r : ℝ) : Continuous (side e f a b r) :=
  c_int (f:=fun x u => part e f a (finer b (2*r) u) x) (joint_side ce cf a b r) _ _

theorem c_core (a r : ℝ) : Continuous (core e f a r) := c_ave (right (c_part ce cf a) _) _
theorem c_base (a r : ℝ) : Continuous (base e f a r) := c_vol (right (c_part ce cf a) _) _

variable (hl : 0 ≤ L)
include hl

theorem total_side (a b r : ℝ) :
    (∫ x in (0:ℝ)..L, side e f a b r x) = layer b (2*r) (portion L a e f) :=
  rectangle (f:=fun x u => part e f a (finer b (2*r) u) x)
    (joint_side ce cf a b r) hl zero_le_one

variable (pe : Function.Periodic e L) (pf : Function.Periodic f L)
include pe pf

theorem total_core (a r : ℝ) :
    (∫ x in (0:ℝ)..L, core e f a r x) = portion L a e f (2*r) :=
  total_ave (right (c_part ce cf a) _) (p_part pe pf _ _) hl _

theorem total_base (a r : ℝ) :
    (∫ x in (0:ℝ)..L, base e f a r x) = 2 * portion L a e f (2*r) :=
  total_vol (right (c_part ce cf a) _) (p_part pe pf _ _) hl _

theorem total_fine (a b r : ℝ) :
    (∫ x in (0:ℝ)..L, fine e f a b r x) = 2 * layer b (2*r) (portion L a e f) := by
  unfold fine
  rw [rectangle (f:=fun x u => part e f a (edge b r u) (x-r*u))
    (joint_fine ce cf a b r) hl (by norm_num)]
  apply Eq.trans _ (edge_integral (c_portion ce cf a L) b r)
  apply intervalIntegral.integral_congr
  intro u _
  exact translate (p_part pe pf a (edge b r u)) (r*u)

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

namespace Choice
variable {a b δ ε r : ℝ} {e f : ℝ → ℝ} (h : Choice a b δ ε)
    (ce : Continuous e) (ne : ∀ x, 0 ≤ e x) (hr : 0 < r)
include h ce ne hr

theorem full {x : ℝ} (fx : load e r x ≤ δ) (f : ℝ → ℝ) :
    fine e f a b r x = vol f r x ∧ side e f a b r x = f x := by
  constructor
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
    dsimp [part]
    rw [h.inside ce ne hr fx hu,one_mul]
  · calc
      _ = ∫ _u in (0:ℝ)..1, f x := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le zero_le_one] at hu
        dsimp [part]
        rw [h.center ce ne hr fx hu,one_mul]
      _ = _ := by simp

theorem empty {x : ℝ} (fx : ε ≤ load e r x) (f : ℝ → ℝ) :
    base e f a r x = 0 ∧ core e f a r x = 0 := by
  have q : ∀ u ∈ [[(-1:ℝ),1]], part e f a (2*r) (x-r*u) = 0 := by
    intro u hu
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
    unfold part
    rw [h.outside ce ne hr fx hu,zero_mul]
  constructor
  · exact (intervalIntegral.integral_congr q).trans (by simp)
  · apply Eq.trans (b:=∫ _u in (-1:ℝ)..1, (0:ℝ))
    · apply intervalIntegral.integral_congr
      intro u hu
      dsimp
      rw [q u hu,mul_zero]
    · simp

omit ce ne hr in
theorem fine_nonneg (e : ℝ → ℝ) (nf : ∀ x, 0 ≤ f x) (r x : ℝ) :
    0 ≤ fine e f a b r x ∧ 0 ≤ side e f a b r x := by
  have j : ∀ R z, 0 ≤ part e f a R z :=
    fun _ _ => mul_nonneg (cut01 h.a0 _).1 (nf _)
  exact ⟨intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => j _ _),
    intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => j _ _)⟩

variable (cf : Continuous f) (nf : ∀ x, 0 ≤ f x)
include cf nf

theorem positive (x : ℝ) : 0 ≤ fine e f a b r x - base e f a r x := by
  apply sub_nonneg.mpr
  have c := right (c_part ce cf a) (2*r)
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((c.comp (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable ..)
    ((right (joint_fine ce cf a b r) x).intervalIntegrable ..)
  intro u hu
  exact mul_le_mul_of_nonneg_right (h.ordered ce ne hr _ hu) (nf _)

omit ne hr in
theorem kernel_cost (x : ℝ) (r : ℝ) :
    core e f a r x ≤ ave f r x := by
  have c : Continuous (fun u => x-r*u) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((cρ.mul ((right (c_part ce cf a) (2*r)).comp c)).intervalIntegrable ..)
    ((cρ.mul (cf.comp c)).intervalIntegrable ..)
  intro u _
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (nf _) (cut01 h.a0 _).2)
    (ρpos u)
end Choice

end

end LengthGrowth.Scale
