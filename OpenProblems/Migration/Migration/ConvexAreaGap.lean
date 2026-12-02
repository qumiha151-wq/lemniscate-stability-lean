import Migration.AffineAreaSquare
import Mathlib.Tactic.Positivity

noncomputable section
open scoped BigOperators

namespace MigrationGeometry.ConvexAreaGap

/-- A finite mixture of triangular probability densities on [0,w] indexed by
the height of the apex. This includes every nonnegative piecewise-linear
concave density on that interval. -/
theorem tent_mixture_variance {ι : Type*} (s : Finset ι)
    (p x : ι → ℝ) {w : ℝ}
    (hp : ∀ i∈s, 0≤p i) (hx : ∀ i∈s, x i∈Set.Icc 0 w)
    (mass : ∑ i∈s,p i=1) :
    let μ := (w+∑ i∈s,p i*x i)/3
    let M := (w^2+w*(∑ i∈s,p i*x i)+∑ i∈s,p i*(x i)^2)/6
    2*(M-μ^2) ≤ μ^2 ∧ w^2/24 ≤ M-μ^2 := by
  let b := ∑ i∈s,p i*x i
  let d := ∑ i∈s,p i*(x i)^2
  have hi : d ≤ w*b := by
    dsimp only [d,b]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have a := mul_le_mul_of_nonneg_left (hx i hi).2 (hx i hi).1
    have t := mul_le_mul_of_nonneg_left a (hp i hi)
    nlinarith only [t]
  have lo : b^2 ≤ d := by
    have nn : 0≤∑i∈s,p i*(x i-b)^2 :=
      Finset.sum_nonneg (fun i hi=>mul_nonneg (hp i hi) (sq_nonneg _))
    have eq : (∑i∈s,p i*(x i-b)^2) = d-2*b*b+b^2 := by
      dsimp only [d]
      simp_rw [show ∀ i, p i*(x i-b)^2=p i*(x i)^2-(2*b)*(p i*x i)+b^2*p i from
        fun _=>by ring]
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        ← Finset.mul_sum,mass,mul_one]
    nlinarith only [eq,nn]
  change 2*((w^2+w*b+d)/6-((w+b)/3)^2)≤((w+b)/3)^2 ∧
    w^2/24≤(w^2+w*b+d)/6-((w+b)/3)^2
  constructor
  · nlinarith only [hi,sq_nonneg b]
  · nlinarith only [lo,sq_nonneg (w-2*b)]

/-- Optimization over all affine offsets extracts the sharp covariance
inequality from monotonicity of the second moments. The earlier mass is one. -/
theorem two_time_covariance {r x y v w : ℝ} (hr : 1<r)
    (mono : ∀a:ℝ, v+(x-a)^2 ≤ r*(w+(y-a)^2)) :
    r*(x-y)^2 ≤ (r-1)*(r*w-v) := by
  have m := mono ((r*y-x)/(r-1))
  have m' := mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr m)
  have id : (r-1)*(r*(w+(y-(r*y-x)/(r-1))^2)-(v+(x-(r*y-x)/(r-1))^2)) =
      (r-1)*(r*w-v)-r*(x-y)^2 := by field_simp [ne_of_gt (sub_pos.mpr hr)]; ring
  linarith

/-- The improved area factor, using both coordinate directions after affine
normalization of the terminal covariance. The determinant bound is squared
to avoid transcendental constants. -/
theorem area_ratio_gt_ten_thirds {r x : ℝ} (hr : 1<r) (hx : 0≤x)
    (separation : 2*r*(1+x)^2 < (r-1)*(r-x^2))
    (determinant : 1≤4*r^3*x^2) : 10/3 < r := by
  have rp : 0<r := by linarith
  have start : 3<r := by
    by_contra! h
    have s : (r-1)*(r-x^2)≤(r-1)*r :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg x]) (sub_nonneg.mpr hr.le)
    nlinarith only [s,separation,mul_nonneg rp.le hx,mul_nonneg rp.le (sq_nonneg x),
      mul_nonneg rp.le (sub_nonneg.mpr h)]
  by_contra! cap
  have cap3 : r^3≤(10/3:ℝ)^3 := by gcongr
  have xlow : 2/25 < x := by
    by_contra! hb
    have cap2 : x^2≤(2/25:ℝ)^2 := by gcongr
    have hprod := mul_le_mul cap3 cap2 (sq_nonneg x) (by norm_num)
    nlinarith only [determinant,hprod]
  have H : r*(r-3)>4*r*x+(3*r-1)*x^2 := by nlinarith only [separation]
  have A := mul_le_mul_of_nonneg_left (le_of_lt xlow) (show 0≤4*r by positivity)
  have B : (8/3:ℝ)*r≤3*r-1 := by linarith
  have B' := mul_le_mul B (show (2/25:ℝ)^2≤x^2 by nlinarith [sq_nonneg (x-2/25)])
    (by norm_num) (by linarith : 0≤3*r-1)
  have U := mul_le_mul_of_nonneg_left cap rp.le
  nlinarith only [H,A,B',U,rp]

end MigrationGeometry.ConvexAreaGap

