import Migration.MomentTotals
import Migration.MomentSquareResult

/-! Norm estimates from the checked sums, maxima and the Gaussian square. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.RestartDuhamel Laurent Launch.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 900000
set_option maxRecDepth 1000

theorem peak_flatten (f : Raw → ℂ) (c : Count → ℕ) (D : ℝ) (pos : 0<D)
    (hmax : ∀x y, c (x.join y)=max (c x) (c y))
    (nz : ∀a : Raw, a.space=0 → f a=0)
    (bound : ∀a, 2*‖f a‖≤(c (countOne a):ℝ)/D)
    (ls : List (List Raw)) (band : ∀l∈ls, Band 0 3698 l) (n : ℤ) :
    peak (row f ls.flatten) n ≤ (peakTotal c ls:ℝ)/(2*D) := by
  induction ls with
  | nil => simp [peak,row,peakTotal]
  | cons l ls ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp band
    rw [List.flatten_cons,row_append,
      show peakTotal c (l::ls)=c (count l)+peakTotal c ls from rfl,
      Nat.cast_add,add_div]
    apply (peak_add ..).trans
    refine add_le_add (row_peak f c (2*D) (by positivity) hmax nz ?_ n a.sorted) (ih b)
    intro u
    rw [mul_comm (2:ℝ) D,←div_div]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_comm]; exact bound u)

theorem static_energy (l : List Raw) (ht : ∀a∈l,a.time=0) (ord : Band 0 3698 l)
    (h : ((count l).w0:ℝ)/(2^57)^2≤52000000) :
    squareMass (row (jet 2) l) ≤ 52000000 := by
  have e : row (jet 2) l=row stat l := by
    unfold row
    congr 1
    apply List.map_congr_left
    intro a ha
    rw [stat,if_pos (ht a ha)]
  rw [e]
  exact (sum_energy stat Count.w0 ((2^57)^2) rfl (fun _ _ => rfl) norm_fixed ord.sorted).trans h

theorem fixed_energy : squareMass fixedSecond ≤ 52000000 := by
  rewrite [fixed_eq]
  exact static_energy angleT0 clock_zero bandT0 (by rewrite [countT0]; norm_num)

theorem by_sum (f : Raw → ℂ) (c : Count → ℕ) (B : ℝ)
    (hzero : c nilCount=0) (hadd : ∀ x y, c (x.join y)=c x+c y)
    (bound : ∀ a, 2*‖f a‖ ≤ (c (countOne a):ℝ)/B)
    {U : ℝ} (hu : (c (count angle):ℝ)/B ≤ U) : mass (row f angle) ≤ U :=
  (sum_cost f c B hzero hadd bound angle).trans hu

theorem by_peak (f : Raw → ℂ) (c : Count → ℕ) (D : ℝ) (pos : 0<D)
    (hmax : ∀x y, c (x.join y)=max (c x) (c y))
    (nz : ∀a : Raw, a.space=0 → f a=0)
    (bound : ∀a, 2*‖f a‖≤(c (countOne a):ℝ)/D)
    {U : ℝ} (hu : (peakTotal c angleBins:ℝ)/(2*D) ≤ U) :
    peakBound (row f angle) U :=
  fun k _ => (peak_flatten f c D pos hmax nz bound angleBins all_bands k.2).trans hu

theorem kernel_table : MomentTable := by
  constructor
  · rewrite [slope_eq]
    refine by_sum (jet 1) Count.v (2^57) rfl (fun _ _ => rfl) norm_v ?_
    rewrite [raw_total]
    norm_num
  · rewrite [second_eq]
    refine by_sum (jet 2) Count.w (2^57) rfl (fun _ _ => rfl) norm_w ?_
    rewrite [raw_total]
    norm_num
  · rewrite [third_eq]
    refine by_sum (jet 3) Count.j (2^57) rfl (fun _ _ => rfl) norm_j ?_
    rewrite [raw_total]
    norm_num
  · rewrite [fourth_eq]
    refine by_sum (jet 4) Count.f (2^57) rfl (fun _ _ => rfl) norm_f ?_
    rewrite [raw_total]
    norm_num
  · rewrite [slope_eq]
    refine by_peak (jet 1) Count.vm (2^57) (by positivity) (fun _ _ => rfl)
      (jet_zero (by decide)) norm_v ?_
    rewrite [vm_total]
    norm_num
  · rewrite [fourth_eq]
    refine by_peak (jet 4) Count.fm (2^57) (by positivity) (fun _ _ => rfl)
      (jet_zero (by decide)) norm_f ?_
    rewrite [fm_total]
    norm_num
  · exact fixed_energy
  · rewrite [rest_eq]
    refine by_sum rest Count.wt (2^57) rfl (fun _ _ => rfl) norm_tail ?_
    rewrite [raw_total]
    norm_num
  · rewrite [gap_eq]
    refine by_sum gap Count.gap (2^57) rfl (fun _ _ => rfl) norm_gap ?_
    rewrite [raw_total]
    norm_num
  · rewrite [selected_all]
    refine by_sum short Count.p 4096 rfl (fun _ _ => rfl) norm_short ?_
    rewrite [raw_total]
    norm_num
  · rewrite [selected_all]
    refine by_peak short Count.pm 4096 (by positivity) (fun _ _ => rfl)
      short_zero norm_short ?_
    rewrite [pm_total]
    norm_num
  · exact actual_square_mass
  · exact actual_square_energy

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.kernel_table
