import Migration.Carrier.SlowHeat.OddHeat

/-! # Sharp paired-angle control and regular embedded loops throughout the past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SlowHeat

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
variable {G R h : ℝ → ℝ} {c : ℝ}

def oval (h : ℝ → ℝ) (q : ℝ) := (cos q : ℂ) + ↑(h q) * Complex.I

theorem oval_eq {x y : ℝ} (a : oval h x = oval h y) : cos x = cos y ∧ h x = h y := by
  simpa [oval,Complex.ext_iff,-Complex.ofReal_cos] using a

theorem no_crossing (p : Function.Periodic h (2*π))
    (g : ∀ q ∈ Ioo 0 π, h (-q) < h q) :
    InjOn (oval h) (Ico 0 (2*π)) := by
  have both {x y : ℝ} (a : x∈Icc 0 π) (b : y∈Icc π (2*π)) (b' : y<2*π)
      (e : oval h x = oval h y) : x=y := by
    have c := oval_eq e
    have w := Real.injOn_cos a (show 2*π-y∈Icc 0 π from
      ⟨by linarith,by linarith [b.1]⟩) (c.1.trans (cos_two_pi_sub y).symm)
    by_cases r : x=π
    · linarith
    have f : x∈Ioo 0 π := ⟨by linarith,lt_of_le_of_ne a.2 r⟩
    have z := g x f
    rw [←p.sub_eq',show 2*π-x=y by linarith,c.2] at z
    exact (lt_irrefl _ z).elim
  intro x hx y hy e
  rcases le_total x π with a|a <;> rcases le_total y π with b|b
  · exact Real.injOn_cos ⟨hx.1,a⟩ ⟨hy.1,b⟩ (oval_eq e).1
  · exact both ⟨hx.1,a⟩ ⟨b,hy.2.le⟩ hy.2 e
  · exact (both ⟨hy.1,b⟩ ⟨a,hx.2.le⟩ hx.2 e.symm).symm
  · have w : 2*π-x=2*π-y := Real.injOn_cos
      ⟨by linarith [hx.2],by linarith⟩ ⟨by linarith [hy.2],by linarith⟩
      (by rw [cos_two_pi_sub,cos_two_pi_sub,(oval_eq e).1])
    linarith

theorem odd_error (p : Function.Periodic R (2*π)) (d : Differentiable ℝ R)
    (b : ∀ x, |deriv R x|≤c) (u : q∈Ioo 0 π) :
    |R q - R (-q)| ≤ π*c*sin q := by
  have c₀ := (abs_nonneg _).trans (b 0)
  have w (x y : ℝ) : |R x - R y| ≤ c * |x-y| := by
    simpa using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => d x) (fun x _ => by simpa using b x) (Set.mem_univ y) (Set.mem_univ x)
  have bound {s : ℝ} (v : 0≤s) (a : s≤π/2) : c * (2*s) ≤ π*c*sin s := by
    have h := Real.mul_le_sin v a
    rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at h
    linarith only [mul_le_mul_of_nonneg_left h c₀]
  rcases le_total q (π/2) with a|a
  · apply (w q (-q)).trans
    rw [abs_of_nonneg (by linarith [u.1] : 0≤q- -q),show q- -q=2*q by ring]
    exact bound u.1.le a
  · rw [←p.sub_eq']
    apply (w q (2*π-q)).trans
    rw [abs_of_nonpos (by linarith [u.2] : q-(2*π-q)≤0),show -(q-(2*π-q))=2*(π-q) by ring]
    simpa using bound (sub_nonneg.mpr u.2.le) (by linarith : π-q≤π/2)

end

/-! ## A uniform test for regularity at every horizontal turn -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
variable {G R h : ℝ → ℝ} {c : ℝ}

theorem even_derivative (p : Function.Periodic G (2*π)) (v : ∀ x, G (-x) = G x)
    (d : Differentiable ℝ G) (s : sin q=0) : deriv G q=0 := by
  obtain ⟨k,w⟩ := Real.sin_eq_zero_iff.mp s
  have a : (k:ℝ)*(2*π) = 2*q := by rw [←w]; ring
  have b := p.int_mul k
  rw [a] at b
  have u : G ∘ (fun x => 2*q-x) = G := funext fun x => b.sub_eq'.trans (v x)
  have i := ((d q).hasDerivAt.comp_of_eq q ((hasDerivAt_id' q).const_sub (2*q))
    (by ring : q = 2*q-q))
  rw [u] at i
  linarith [i.unique (d q).hasDerivAt]

theorem regular (d : Differentiable ℝ h)
    (a : ∀ q, sin q=0 → deriv h q≠0) (q : ℝ) : deriv (oval h) q ≠ 0 := by
  have w := (hasDerivAt_cos q).ofReal_comp.add ((d q).hasDerivAt.ofReal_comp.mul_const Complex.I)
  rw [show deriv (oval h) q = _ from w.deriv]
  intro b
  have s : sin q=0 := by simpa [-Complex.ofReal_sin] using congrArg Complex.re b
  exact a _ s (by simpa [-Complex.ofReal_sin] using congrArg Complex.im b)

namespace Band
variable (B : Band)

theorem U_periodic (e D t : ℝ) : Function.Periodic (B.U e D t) (2*π) := by
  intro q
  have a (i : ℕ) : sin (mode i*(q+2*π)) = sin (mode i*q) := by
    rw [show mode i*(q+2*π) = mode i*q + ↑(2*i+1:ℕ)*(2*π) by unfold mode; push_cast; ring,
      sin_add_nat_mul_two_pi]
  simp only [U,sin_add_two_pi,a]

theorem d_lower (p : 0≤D) (e t : ℝ) : e≤B.d e D t := by
  rw [B.thickness]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg p B.L_pos.le)
    (sum_nonneg fun i _ => mul_nonneg (mode_pos _).le (B.amp_nonneg _ _)))

theorem turn (s : sin q=0) (e D t : ℝ) : B.Z e D t q = B.d e D t * cos q := by
  obtain ⟨k,w⟩ := Real.sin_eq_zero_iff.mp s
  have a (i : ℕ) : cos (mode i*q) = cos q := by
    rw [show mode i*q = q + ↑((i:ℤ)*k)*(2*π) by rw [←w]; unfold mode; push_cast; ring,
      cos_add_int_mul_two_pi]
  rw [Z,B.thickness]
  simp only [a,←sum_mul]
  ring

end Band

end

/-! ## Quantitative separation and immersion for arbitrary even backgrounds with small asymmetric errors -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
variable {G R h : ℝ → ℝ} {c : ℝ}

namespace Band
variable (B : Band)

/-- Even heights are unrestricted in size. Only the slope of the nonsymmetric
part affects the conclusion. -/
theorem simple (p : 0≤D) (u : t≤0) (even : ∀ x, G (-x)=G x)
    (pg : Function.Periodic G (2*π)) (dg : Differentiable ℝ G)
    (pr : Function.Periodic R (2*π)) (dr : Differentiable ℝ R)
    (b : ∀ x, |deriv R x|≤c) (small : π*c<2*e) :
    let H := G + B.U e D t + R
    Function.Periodic (oval H) (2*π) ∧ InjOn (oval H) (Ico 0 (2*π)) ∧
      (∀ q, deriv (oval H) q ≠ 0) ∧
      (∀ q ∈ Ioo 0 π, (2*e-π*c)*sin q ≤ H q - H (-q)) := by
  intro H
  have period : Function.Periodic H (2*π) := (pg.add (B.U_periodic e D t)).add pr
  have k := (abs_nonneg _).trans (b 0)
  have w : c<e := by linarith [mul_le_mul_of_nonneg_right Real.two_le_pi k]
  have gap (q : ℝ) (a : q ∈ Ioo 0 π) : (2*e-π*c)*sin q ≤ H q - H (-q) := by
    have i := B.U_gap p u a e
    have j := (abs_le.mp (odd_error pr dr b a)).1
    simp only [H,Pi.add_apply,even q]
    linarith
  refine ⟨fun q => by rw [oval,oval,cos_add_two_pi,period],
    no_crossing period (fun q a => sub_pos.mp
      (lt_of_lt_of_le (mul_pos (sub_pos.mpr small) (sin_pos_of_pos_of_lt_pi a.1 a.2))
        (gap q a))),?_,gap⟩
  have dh : Differentiable ℝ H :=
    (dg.add (fun q => (B.U_q e D t q).differentiableAt)).add dr
  apply regular dh
  intro q s
  have a := (((dg q).hasDerivAt.add (B.U_q e D t q)).add (dr q).hasDerivAt).deriv
  rw [even_derivative pg even dg s,zero_add,B.turn s] at a
  have m : |cos q| = 1 := Real.abs_cos_eq_one_iff.mpr (Real.sin_eq_zero_iff.mp s)
  have i := B.d_lower p e t
  intro eq
  have j : B.d e D t*cos q = -deriv R q := eq_neg_of_add_eq_zero_left (a.symm.trans eq)
  have l := congrArg abs j
  rw [abs_mul,m,abs_neg,mul_one,abs_of_nonneg (k.trans (w.le.trans i))] at l
  linarith [b q]

end Band

end

end SlowHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowHeat.odd_error
#print axioms MigrationGeometry.Carrier.SlowHeat.no_crossing
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.turn
#print axioms MigrationGeometry.Carrier.SlowHeat.regular
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.simple
