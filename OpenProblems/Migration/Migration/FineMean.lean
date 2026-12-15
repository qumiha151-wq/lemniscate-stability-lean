import Migration.FineNumbers
import Migration.FineInvert
import Migration.ScalarExtract

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
open PhysicalModes GeometricRate Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open AngleRecovery AngleRecovery.Parametric

theorem identity (x : ℝ) :
    evalAt (-(6738:ℕ):ℤ) expr x = (den:ℂ)*proxy x := by
  have a : evalAt (-(53:ℕ):ℤ) (encode data) x =
      ((2^21:ℕ):ℂ)*((wave x:ℂ)*Complex.I) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact eval_wave x
  have b : evalAt (-(1:ℕ):ℤ) adjust x =
      ((2^256:ℕ):ℂ)*(((-(alpha*Real.sin x):ℝ):ℂ)*Complex.I) := by
    rw [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    exact eval_adjust x
  have p := scaled (d:=7) a
  have q := scaled (d:=3) b
  have i : (2:ℕ)^7=128 := by decide
  have j : (2:ℕ)^3=8 := by decide
  rw [i,show (128:ℕ)-1=127 by decide] at p
  rw [j,show (8:ℕ)-1=7 by decide] at q
  rw [expr,eval_mul (show (-(6738:ℕ):ℤ)=left 53 7+left 1 3 by decide),p,q,den,
    Nat.cast_mul,proxy]
  exact mul_mul_mul_comm ..

theorem scaled_mean {P : Pair} {n D : ℕ} {f : ℝ → ℂ}
    (h : ∀ x, evalAt (-(n:ℤ)) P x = (D:ℂ)*f x) :
    (D:ℂ)*average f = (P.1.poly.coeff n:ℂ)+(P.2.poly.coeff n:ℂ)*Complex.I := by
  have e := pair_coeff P n
  change meanX (fun x => evalAt (-(n:ℤ)) P x) = _ at e
  simp_rw [h] at e
  rw [meanX,intervalIntegral.integral_const_mul,mul_div_assoc] at e
  simpa only [ExactInitial.average,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul] using e

theorem small_mean {x : ℂ} {a b : ℤ} {D : ℕ} (d : 0 < D)
    (h : (D:ℂ)*x = (a:ℂ)+(b:ℂ)*Complex.I)
    (e : (a.natAbs+b.natAbs)*2^224 ≤ D) : ‖x‖ ≤ 1/2^224 := by
  have y := norm_add_le (a:ℂ) ((b:ℂ)*Complex.I)
  rw [←h,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_natCast,
    Complex.norm_intCast,Complex.norm_intCast] at y
  have q : (|((a:ℤ):ℝ)| + |((b:ℤ):ℝ)|)*2^224 ≤ (D:ℝ) := by
    have w := (Nat.cast_le (α:=ℝ)).mpr e
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs] using w
  apply le_of_mul_le_mul_left _ (by exact_mod_cast d : (0:ℝ)<D)
  exact y.trans (by rw [←mul_div_assoc,mul_one,le_div_iff₀ (by norm_num)]; exact q)

theorem mean_bound : ‖average proxy‖ ≤ 1/2^224 :=
  small_mean (D:=den) (by unfold den scale; positivity)
    (scaled_mean (n:=6738) (P:=expr) identity) coefficient

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.identity
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.scaled_mean
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.mean_bound
