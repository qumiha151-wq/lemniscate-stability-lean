import LengthGrowth.ActualFlow.RotatingMotion
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Global solutions of the unmodified five-coordinate shooting equation.
The logarithmic energy estimate also holds after multiplying the entire
vector field by any scalar between zero and one. -/

noncomputable section
open Set Metric Filter Topology
open scoped NNReal
namespace LengthGrowth.RotatingFront.Short
open Matching
set_option maxHeartbeats 1200000

def pathEnergy (x : State) : ℝ :=
  1 + x 0^4/4 + x 1^2 + x 2^2 + x 3^2 + x 4^2

theorem pathEnergy_pos (x : State) : 0 < pathEnergy x := by
  unfold pathEnergy
  positivity

theorem norm_le_pathEnergy (x : State) : ‖x‖ ≤ 1 + pathEnergy x := by
  have h (i : Fin 5) : x i ^ 2 ≤ pathEnergy x := by
    have d : 0 ≤ x 0^4 := by positivity
    unfold pathEnergy
    fin_cases i <;> norm_num <;>
      linarith! only [d,sq_nonneg (x 0^2-2),sq_nonneg (x 1),sq_nonneg (x 2),
        sq_nonneg (x 3),sq_nonneg (x 4)]
  have p := pathEnergy_pos x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  nlinarith only [h i,sq_abs (x i),sq_nonneg (|x i|-1),p]

private def workRate (x : State) : ℝ := 2*x 1*x 2 + 2*x 2*x 4 + x 3

private theorem rate_bound (x : State) : |workRate x| ≤ 2 * pathEnergy x := by
  have d : 0 ≤ x 0^4 := by positivity
  rw [workRate,pathEnergy,abs_le]
  constructor
  · linarith only [d,sq_nonneg (x 1+x 2),sq_nonneg (x 2+x 4),
      sq_nonneg (x 3+1),sq_nonneg (x 1),sq_nonneg (x 3),sq_nonneg (x 4)]
  · linarith only [d,sq_nonneg (x 1-x 2),sq_nonneg (x 2-x 4),
      sq_nonneg (x 3-1),sq_nonneg (x 1),sq_nonneg (x 3),sq_nonneg (x 4)]

private theorem energy_derivative {y : ℝ → State} {s r : ℝ}
    (dy : HasDerivAt y (r • motion (y s)) s) :
    HasDerivAt (fun t => pathEnergy (y t)) (r * workRate (y s)) s := by
  have h := hasDerivAt_pi.mp dy
  have k : HasDerivAt (fun t => y t 0) (r * y s 1) s := h 0
  have p : HasDerivAt (fun t => y t 1) (r * (y s 2 - y s 0^3/2)) s := h 1
  have f : HasDerivAt (fun t => y t 2) (r * (y s 0*y s 3 + y s 4)) s := h 2
  have g : HasDerivAt (fun t => y t 3) (r * (1/2-y s 0*y s 2)) s := h 3
  have o : HasDerivAt (fun t => y t 4) (r * 0) s := h 4
  have j := (((k.pow 4).div_const 4).const_add 1).add (p.pow 2)
  apply (((j.add (f.pow 2)).add (g.pow 2)).add (o.pow 2)).congr_deriv
  unfold workRate
  ring

private def scale (B : ℝ) (x : State) := Real.smoothTransition (B + 1 - pathEnergy x)
private def cut (B : ℝ) (x : State) := scale B x • motion x

private theorem smooth_motion : ContDiff ℝ 1 motion := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [motion] <;> fun_prop

private theorem smooth_cut (B : ℝ) : ContDiff ℝ 1 (cut B) := by
  have h : ContDiff ℝ 1 (fun x : State => B + 1 - pathEnergy x) := by
    unfold pathEnergy
    fun_prop
  have s : ContDiff ℝ 1 (scale B) := (Real.smoothTransition.contDiff (n:=1)).comp h
  exact s.smul smooth_motion

private theorem cut_bound (B : ℝ) : ∃ L : ℝ≥0, ∀ x, ‖cut B x‖ ≤ (L:ℝ) := by
  obtain ⟨R,h⟩ := (isCompact_closedBall (0 : State) (B+2)).exists_bound_of_continuousOn
    (smooth_cut B).continuous.continuousOn
  refine ⟨R.toNNReal,fun x => ?_⟩
  by_cases hx : B + 1 ≤ pathEnergy x
  · have z : scale B x = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)
    simp [cut,z]
  · apply (h x _).trans (Real.le_coe_toNNReal R)
    rw [mem_closedBall,dist_zero_right]
    linarith only [norm_le_pathEnergy x,hx]

private theorem cut_path (initial : State) (B T : ℝ) (pos : 0 < T) :
    ∃ y : ℝ → State, y 0 = initial ∧ ∀ s ∈ Ioo (-T) T, HasDerivAt y (cut B (y s)) s := by
  obtain ⟨L,hL⟩ := cut_bound B
  let r := ((L:ℝ)*T).toNNReal
  obtain ⟨K,hK⟩ := (smooth_cut B).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall initial (r:ℝ)) (isCompact_closedBall ..)
  let t₀ : Icc (-T) T := ⟨0,by constructor <;> linarith⟩
  have hf : IsPicardLindelof (fun _ => cut B) t₀ initial r 0 L K := by
    refine ⟨fun _ _ => hK, fun _ _ => continuousOn_const, fun _ _ x _ => hL x, ?_⟩
    simp [t₀,r]
  obtain ⟨y,hy,d⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨y,hy,fun s hs => (d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

private theorem cutoff_energy {B T : ℝ} (pos : 0 < T) {y : ℝ → State}
    (dy : ∀ s ∈ Ioo (-T) T, HasDerivAt y (cut B (y s)) s)
    (s : ℝ) (hs : s ∈ Ioo (-T) T) :
    pathEnergy (y s) ≤ Real.exp (Real.log (pathEnergy (y 0)) + 2*T) := by
  let f := fun t => Real.log (pathEnergy (y t))
  have d (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      HasDerivAt f ((scale B (y t)*workRate (y t))/pathEnergy (y t)) t :=
    (energy_derivative (r:=scale B (y t)) (dy t ht)).log (pathEnergy_pos (y t)).ne'
  have bound (t : ℝ) (ht : t ∈ Ioo (-T) T) : ‖deriv f t‖ ≤ 2 := by
    have hp := pathEnergy_pos (y t)
    have u : 0 ≤ scale B (y t) := Real.smoothTransition.nonneg _
    have v : scale B (y t) ≤ 1 := Real.smoothTransition.le_one _
    rw [(d t ht).deriv,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg u]
    apply (div_le_iff₀ hp).mpr
    exact (mul_le_of_le_one_left (abs_nonneg _) v).trans (rate_bound _)
  have est := (convex_Ioo (-T) T).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (d t ht).differentiableAt) bound
    (show (0:ℝ) ∈ Ioo (-T) T from ⟨neg_lt_zero.mpr pos,pos⟩) hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at est
  have le : f s ≤ f 0 + 2*T := by
    linarith only [(abs_le.mp est).2, (abs_lt.mpr hs : |s| < T)]
  simpa only [f,Real.exp_log (pathEnergy_pos _)] using Real.exp_le_exp.mpr le

/-- The truncated trajectory never enters a region where the field changes. -/
theorem finite_path (initial : State) (T : ℝ) (hT : 0 ≤ T) :
    ∃ y : ℝ → State, y 0 = initial ∧
      ∀ s ∈ Icc (-T) T, HasDerivAt y (motion (y s)) s := by
  let B := Real.exp (Real.log (pathEnergy initial) + 2*(T+1))
  have p : 0 < T + 1 := by linarith
  obtain ⟨y,hy,dy⟩ := cut_path initial B (T+1) p
  refine ⟨y,hy,fun s hs => ?_⟩
  have mem : s ∈ Ioo (-(T+1)) (T+1) := by
    constructor <;> linarith only [hs.1,hs.2]
  have b := cutoff_energy p dy s mem
  rw [hy] at b
  have q : scale B (y s) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    change pathEnergy (y s) ≤ B at b
    linarith only [b]
  simpa only [cut,q,one_smul] using dy s mem

theorem paths_agree {y z : ℝ → State} {T : ℝ} (p : 0 < T)
    (dy : ∀ s ∈ Icc (-T) T, HasDerivAt y (motion (y s)) s)
    (dz : ∀ s ∈ Icc (-T) T, HasDerivAt z (motion (z s)) s)
    (he : y 0 = z 0) : EqOn y z (Icc (-T) T) := by
  have cy := HasDerivAt.continuousOn dy
  have cz := HasDerivAt.continuousOn dz
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn cy
  obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn cz
  let U := closedBall (0:State) (max R S)
  obtain ⟨K,hK⟩ := smooth_motion.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:State) (max R S)) (isCompact_closedBall ..)
  have h : ∀ _t ∈ Ioo (-T) T, LipschitzOnWith K motion U := fun _ _ => hK
  refine ODE_solution_unique_of_mem_Icc (v:=fun _ => motion) (s:=fun _ => U)
    h ⟨neg_lt_zero.mpr p,p⟩ cy (fun t ht => dy t (Ioo_subset_Icc_self ht)) ?_
      cz (fun t ht => dz t (Ioo_subset_Icc_self ht)) ?_ he
  · intro t ht
    rw [mem_closedBall,dist_zero_right]
    exact (hR t (Ioo_subset_Icc_self ht)).trans (le_max_left ..)
  · intro t ht
    rw [mem_closedBall,dist_zero_right]
    exact (hS t (Ioo_subset_Icc_self ht)).trans (le_max_right ..)

theorem path_unique {y z : ℝ → State}
    (dy : ∀ s, HasDerivAt y (motion (y s)) s)
    (dz : ∀ s, HasDerivAt z (motion (z s)) s) (he : y 0 = z 0) : y = z := by
  funext s
  exact paths_agree (show 0 < |s|+1 by positivity)
    (fun t _ => dy t) (fun t _ => dz t) he
    (show s ∈ Icc (-(|s|+1)) (|s|+1) from abs_le.mp (by linarith))

/-- Every initial state admits an exact trajectory on the whole arclength line.
The angular frequency stays equal to its prescribed fifth coordinate. -/
theorem exists_global_path (initial : State) :
    ∃ y : ℝ → State, y 0 = initial ∧
      ∀ s, HasDerivAt y (motion (y s)) s ∧ y s 4 = initial 4 := by
  choose Y hY dY using fun s : ℝ => finite_path initial (|s|+1) (by positivity)
  let y := fun s => Y s s
  have h₀ : y 0 = initial := hY 0
  have local_eq (s : ℝ) : y =ᶠ[𝓝 s] Y s := by
    have openBall : {t : ℝ | |t| < |s|+1} ∈ 𝓝 s :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (show |s| < |s|+1 by linarith)
    filter_upwards [openBall] with t ht
    change |t| < |s|+1 at ht
    let T := min (|t|+1) (|s|+1)
    have p : 0 < T := lt_min (by positivity) (by positivity)
    have hit : t ∈ Icc (-T) T := abs_le.mp (le_min (by linarith) ht.le)
    have left : Icc (-T) T ⊆ Icc (-(|t|+1)) (|t|+1) :=
      Icc_subset_Icc (neg_le_neg (min_le_left ..)) (min_le_left ..)
    have right : Icc (-T) T ⊆ Icc (-(|s|+1)) (|s|+1) :=
      Icc_subset_Icc (neg_le_neg (min_le_right ..)) (min_le_right ..)
    exact paths_agree p (fun u hu => dY t u (left hu)) (fun u hu => dY s u (right hu))
      ((hY t).trans (hY s).symm) hit
  have dy (s : ℝ) : HasDerivAt y (motion (y s)) s :=
    (dY s s (abs_le.mp (by linarith : |s| ≤ |s|+1))).congr_of_eventuallyEq (local_eq s)
  have dw (s : ℝ) : HasDerivAt (fun t => y t 4) 0 s := hasDerivAt_pi.mp (dy s) 4
  refine ⟨y,h₀,fun s => ⟨dy s,?_⟩⟩
  have e := is_const_of_deriv_eq_zero (fun t => (dw t).differentiableAt)
    (fun t => (dw t).deriv) s 0
  simpa only [h₀] using e

theorem exists_path (initial : Matching.State) :
    ∃ y : ℝ → Matching.State, y 0 = initial ∧ ∀ s ∈ Set.Icc (0:ℝ) 48,
      HasDerivAt y (Matching.motion (y s)) s ∧ y s 4 = initial 4 := by
  obtain ⟨y,h,dy⟩ := exists_global_path initial
  exact ⟨y,h,fun s _ => dy s⟩

#print axioms path_unique
#print axioms exists_global_path
#print axioms exists_path

end LengthGrowth.RotatingFront.Short
