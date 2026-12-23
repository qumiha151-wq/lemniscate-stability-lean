import Migration.Carrier.WaveFlow.DecayingSeries

/-! # Real products in the space of decaying waves -/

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

def overlap (n m : ℤ) := strip n * strip m / strip (n+m)

theorem overlap_nonneg (n m : ℤ) : 0 ≤ overlap n m :=
  div_nonneg (mul_nonneg (strip_pos _).le (strip_pos _).le) (strip_pos _).le

theorem overlap_le (n m : ℤ) : overlap n m ≤ 1 :=
  (div_le_one (strip_pos _)).mpr (strip_mul ..)

def factor (n m : ℤ) : Line :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => ((fall t * overlap n m : ℝ):ℂ))
    (Complex.continuous_ofReal.comp (fall_cont.mul continuous_const)) 1
    (fun t => by
      rw [Complex.norm_real,Real.norm_of_nonneg
        (mul_nonneg (fall_pos t).le (overlap_nonneg ..))]
      exact (mul_le_of_le_one_right (fall_pos _).le (overlap_le ..)).trans (fall_le _))

theorem factor_bound (n m : ℤ) : ‖factor n m‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro t
  change ‖((fall t * overlap n m : ℝ):ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (fall_pos t).le (overlap_nonneg ..))]
  exact (mul_le_of_le_one_right (fall_pos _).le (overlap_le ..)).trans (fall_le _)

def term (u v : Waves) (p : ℤ × ℤ) :=
  place (p.1+p.2) (factor p.1 p.2 * (u p.1 * v p.2))

theorem term_bound (u v : Waves) (p : ℤ × ℤ) :
    ‖term u v p‖ ≤ ‖u p.1‖ * ‖v p.2‖ := by
  rw [term,place_norm]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (factor_bound ..)).trans
    (norm_mul_le ..))

theorem term_total (u v : Waves) : Summable (term u v) ∧
    ‖∑' p, term u v p‖ ≤ ‖u‖ * ‖v‖ := by
  have s := (absolute u).mul_of_nonneg (absolute v) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h := s.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound u v)
  have e := (absolute u).hasSum.mul (absolute v).hasSum s
  rw [norm_sum,norm_sum] at e
  exact ⟨s.of_norm_bounded (term_bound u v),
    (norm_tsum_le_tsum_norm h).trans (hasSum_le (term_bound u v) h.hasSum e)⟩

def product : Waves →L[ℝ] Waves →L[ℝ] Waves :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v => ∑' p, term u v p)
    (fun u w v => by
      apply HasSum.tsum_eq
      apply (((term_total u v).1.hasSum).add ((term_total w v).1.hasSum)).congr_fun
      intro p
      simp only [term,lp.coeFn_add,Pi.add_apply,add_mul,mul_add,map_add])
    (fun a u v => by
      apply HasSum.tsum_eq
      apply (((term_total u v).1.hasSum).const_smul a).congr_fun
      intro p
      simp only [term,lp.coeFn_smul,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,map_smul])
    (fun u v w => by
      apply HasSum.tsum_eq
      apply (((term_total u v).1.hasSum).add ((term_total u w).1.hasSum)).congr_fun
      intro p
      simp only [term,lp.coeFn_add,Pi.add_apply,mul_add,map_add])
    (fun a u v => by
      apply HasSum.tsum_eq
      apply (((term_total u v).1.hasSum).const_smul a).congr_fun
      intro p
      simp only [term,lp.coeFn_smul,Pi.smul_apply,mul_smul_comm,map_smul]))
    1 (fun u v => by rw [one_mul]; exact (term_total u v).2)

theorem product_sum (u v : Waves) : HasSum (term u v) (product u v) :=
  (term_total ..).1.hasSum

end

/-! ## A real product that is exact at every space-time point -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

theorem carrier_product (n m : ℤ) (t x : ℝ) :
    carrier (n+m) 0 t x * factor n m t = carrier n 0 t x * carrier m 0 t x := by
  change _ * ((fall t * overlap n m : ℝ):ℂ) = _
  simp only [carrier,Int.cast_add,Frequency.tone_add,overlap,Complex.ofReal_mul,Complex.ofReal_div]
  have h : (strip (n+m):ℂ) ≠ 0 := by exact_mod_cast (strip_pos _).ne'
  field_simp

theorem term_read (u v : Waves) (t x : ℝ) (p : ℤ × ℤ) :
    read 0 t x (term u v p) =
      (carrier p.1 0 t x * u p.1 t) * (carrier p.2 0 t x * v p.2 t) := by
  rw [term,read_place,BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.mul_apply,
    ←mul_assoc,carrier_product]
  ring

private theorem mul_sum {a b : ℂ} {w : Waves} {p : ℤ × ℤ → Waves} {f g : ℤ → ℂ}
    (L : Waves →L[ℝ] ℂ) (s : HasSum p w) (r : HasSum f a) (q : HasSum g b)
    (e : ∀ z : ℤ × ℤ, L (p z) = f z.1 * g z.2) :
    L w = a*b := by
  have d : HasSum (fun z : ℤ × ℤ => f z.1*g z.2) (L w) :=
    (L.hasSum s).congr_fun fun z => (e z).symm
  exact d.unique (r.mul q d.summable)

theorem read_product (u v : Waves) (t x : ℝ) :
    read 0 t x (product u v) = read 0 t x u * read 0 t x v :=
  mul_sum (read 0 t x) (product_sum u v) (read_sum 0 t x u) (read_sum 0 t x v)
    (term_read u v t x)

def reflectLine (n : ℤ) : Line →L[ℝ] Waves :=
  (place (-n)).comp (starL' ℝ (A:=Line)).toContinuousLinearMap

theorem reflect_bound (n : ℤ) (f : Line) : ‖reflectLine n f‖ ≤ 1 * ‖f‖ := by
  change ‖place (-n) (star f)‖ ≤ _
  rw [place_norm,norm_star,one_mul]

def reflect : Waves →L[ℝ] Waves := assemble reflectLine 1 reflect_bound

theorem read_reflect (u : Waves) (t x : ℝ) :
    read 0 t x (reflect u) = conj (read 0 t x u) := by
  apply ((read 0 t x).hasSum (assemble_sum reflectLine 1 reflect_bound u)).unique
  apply (read_sum 0 t x u).star.congr_fun
  intro n
  symm
  change conj (carrier n 0 t x * u n t) = read 0 t x (place (-n) (star (u n)))
  rw [read_place,BoundedContinuousFunction.star_apply]
  simp only [carrier,strip_neg,Int.cast_neg,map_mul,Complex.conj_ofReal,Frequency.tone_conj,
    pow_zero,map_one,Complex.star_def]

def realPart : Waves →L[ℝ] Waves :=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ Waves + reflect)

theorem read_real (u : Waves) (t x : ℝ) :
    read 0 t x (realPart u) = (view t x u : ℂ) := by
  change read 0 t x ((1/2:ℝ) • (u+reflect u)) = ((read 0 t x u).re:ℂ)
  rw [map_smul,map_add,read_reflect,Complex.real_smul,Complex.add_conj]
  push_cast
  ring

/-- Real multiplication is exact even on nonsymmetric input coefficients. -/
def times : Waves →L[ℝ] Waves →L[ℝ] Waves := product.comp realPart

theorem view_times (u v : Waves) (t x : ℝ) :
    view t x (times u v) = view t x u * view t x v := by
  change (read 0 t x (product (realPart u) v)).re = _
  rw [read_product,read_real,Complex.re_ofReal_mul]
  rfl

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.product_sum
#print axioms MigrationGeometry.Carrier.WaveFlow.read_product
#print axioms MigrationGeometry.Carrier.WaveFlow.view_times
