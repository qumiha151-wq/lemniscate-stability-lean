import Migration.MomentAtoms

/-! Recover the four derivative arrays algebraically from the stored list. -/

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.RestartDuhamel Laurent Launch.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000

set_option maxHeartbeats 1200000

def gauss (x y : ℤ) : ℂ := x + y * Complex.I
def jet (k : ℕ) (a : Raw) : ℂ :=
  (Complex.I*(a.space:ℂ))^k * gauss a.re a.im / 2^57
def short (a : Raw) : ℂ := gauss (pr a) (pi a) / 4096
def stat (a : Raw) : ℂ := if a.time=0 then jet 2 a else 0
def rest (a : Raw) : ℂ := if a.time=0 then 0 else jet 2 a
def gap (a : Raw) : ℂ := jet 1 a - short a

theorem pair_zero (j : ℤ) (n : ℕ) : pair j n 0=0 := by simp [pair]

theorem cell_zero (a : Raw) : cell a 0=0 := by simp [cell,pair_zero]

theorem pair_sub (j : ℤ) (n : ℕ) (x y : ℂ) :
    pair j n (x-y)=pair j n x-pair j n y := by
  simp only [pair,map_sub,Finsupp.single_sub]
  abel

theorem cell_sub (a : Raw) (x y : ℂ) :
    cell a (x-y)=cell a x-cell a y := by
  unfold cell
  split
  · exact pair_sub ..
  · rw [sub_div,pair_sub,pair_sub]
    abel

theorem row_sub (f g : Raw → ℂ) (l : List Raw) :
    row f l - row g l = row (fun a => f a-g a) l := by
  induction l with
  | nil => simp [row]
  | cons a l ih =>
    rw [row_cons,row_cons,row_cons,cell_sub,←ih]
    abel

private theorem diff_pair (j : ℤ) (n : ℕ) (z : ℂ) :
    dx (pair j n z) = pair j n (Complex.I*(n:ℂ)*z) := by
  simp only [dx,pair,twist_add,twist_single,map_mul,map_natCast,Complex.conj_I,
    Int.cast_natCast, Int.cast_neg]
  congr 2
  ring

theorem diff_cell (a : Raw) (z : ℂ) :
    dx (cell a z) = cell a (Complex.I*(a.space:ℂ)*z) := by
  unfold cell
  split
  · exact diff_pair ..
  · rw [show ∀ p q : Series, dx (p+q)=dx p+dx q from fun _ _ => twist_add _ _ _,
      diff_pair,diff_pair,←mul_div_assoc]

theorem diff_row (k : ℕ) (l : List Raw) : dx (row (jet k) l) = row (jet (k+1)) l := by
  induction l with
  | nil => simp [row,dx,twist]
  | cons a l ih =>
    rw [row_cons, row_cons,show ∀ p q : Series, dx (p+q)=dx p+dx q from fun _ _ => twist_add _ _ _,
      diff_cell,ih]
    have e : Complex.I*(a.space:ℂ)*jet k a=jet (k+1) a := by unfold jet;ring
    rw [e]

private theorem pair_scale (j : ℤ) (n : ℕ) (z : ℂ) :
    scale (1/2^57) (pair j n z) = pair j n (z/2^57) := by
  simp only [pair,scale,twist_add,twist_single,map_div₀,map_pow,map_ofNat]
  rw [one_div,inv_mul_eq_div,inv_mul_eq_div]

private theorem time_pair (j : ℤ) (n : ℕ) (z : ℂ) :
    convolve (Finsupp.single (j,0) (1/2)) (pair 0 n z) = pair j n (z/2) := by
  rw [convolve_single,pair,Finsupp.sum_add_index' (by simp) (by simp [mul_add,Finsupp.single_add]),
    Finsupp.sum_single_index (by simp),Finsupp.sum_single_index (by simp)]
  simp only [pair,Prod.mk_add_mk,add_zero,zero_add,map_div₀,map_ofNat]
  rw [one_div,inv_mul_eq_div,inv_mul_eq_div]

private theorem split_cell (a : Raw) (z : ℂ) :
    scale (1/2^57) (convolve (harmonic a.time) (pair 0 a.space z)) = cell a (z/2^57) := by
  rw [harmonic,convolve_left_add,time_pair,time_pair,
    show ∀ p q : Series, scale (1/2^57) (p+q)=scale (1/2^57) p+scale (1/2^57) q from
      fun _ _ => twist_add _ _ _,pair_scale,pair_scale,cell]
  rw [show z / 2 / 2^57 = z / 2^57 / 2 by ring]
  split
  · rename_i ht
    rw [ht,Int.ofNat_zero,neg_zero]
    simp only [pair,map_div₀,map_pow,map_ofNat]
    rw [add_add_add_comm,←Finsupp.single_add,←Finsupp.single_add,add_halves,add_halves]
  · rfl

private theorem single_dx (a : Raw) :
    dx (scale (1/2^57) (convolve (harmonic a.time) (spatialPair a))) = cell a (jet 1 a) := by
  by_cases e : a.space=0
  · have hz : jet 1 a = 0 := by simp [jet,e]
    rw [hz,cell_zero,spatialPair,if_pos e,dx_scale]
    have eqn : dx (convolve (harmonic a.time) (Finsupp.single (0,0) (a.re:ℂ))) = 0 := by
      unfold harmonic
      rw [convolve_left_add,show ∀ p q : Series, dx (p+q)=dx p+dx q from fun _ _ => twist_add _ _ _,
        dx_time_product,dx_time_product]
      simp [dx,twist_single,convolve]
    rw [eqn]
    simp [scale,twist]
  · have p : spatialPair a = pair 0 a.space (gauss a.re a.im) := by
      simp [spatialPair,e,pair,gauss,sub_eq_add_neg]
    rw [p,split_cell,diff_cell,jet,pow_one,mul_div_assoc]

theorem recover_slope (l : List Raw) :
    dx (joint harmonic l (2^57)) = row (jet 1) l := by
  induction l with
  | nil => simp [joint,scale,twist,row,dx]
  | cons a l ih =>
    unfold joint at *
    rw [show ((2^57:ℕ):ℂ)=(2:ℂ)^57 by norm_num] at *
    rw [List.map_cons,List.sum_cons,row_cons,show ∀ p q : Series,
      scale (1/2^57) (p+q)=scale (1/2^57) p+scale (1/2^57) q from fun _ _ => twist_add _ _ _,
      show ∀ p q : Series, dx (p+q)=dx p+dx q from fun _ _ => twist_add _ _ _,single_dx,ih]

theorem slope_eq : slopeSeries = row (jet 1) angle := recover_slope angle
theorem second_eq : secondSeries = row (jet 2) angle := by rw [secondSeries,slope_eq,diff_row]
theorem third_eq : dx secondSeries = row (jet 3) angle := by rw [second_eq,diff_row]
theorem fourth_eq : fourthSeries = row (jet 4) angle := by rw [fourthSeries,third_eq,diff_row]

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.fourth_eq
