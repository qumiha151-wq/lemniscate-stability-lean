import Migration.RiccatiTubeLoss

namespace MigrationGeometry.NormalJacobi.RiccatiRows

structure Row where
  k : Nat
  w : Nat
  dk : Nat
  dw : Nat
  margin : Nat
  deriving Repr

def scale : Nat := 2^48

def admissible (q : Row) : Bool :=
  let x := 7*(q.k*q.dw+(q.w+q.dw)*q.dk)*scale^2
  let cap := 2*q.margin*scale^3
  decide ((2*q.w+q.dw)*q.dw*scale^2+10*(q.k+q.dk)^3*q.dk+x < cap ∧
    5*(2*q.k+q.dk)*q.dk*scale^2+x < cap)

noncomputable def val (n : Nat) : ℝ := (n:ℝ)/(scale:ℝ)

theorem physical_coefficients (q : Row) (ok : admissible q=true) {k K w W : ℝ}
    (baseK : |k|≤val q.k) (baseW : |w|≤val q.w)
    (deltaK : |K-k|≤val q.dk) (deltaW : |W-w|≤val q.dw) :
    ((W^2-w^2)/2-(5/4)*(K^4-k^4)+|7*(K*W-k*w)|/2 ≤ val q.margin) ∧
    ((5/2)*(K^2-k^2)+|7*(K*W-k*w)|/2 ≤ val q.margin) := by
  have checks:=of_decide_eq_true ok
  let d : ℝ := scale
  have hd : 0<d := by dsimp [d,scale]; norm_num
  have first : (2*(q.w:ℝ)+q.dw)*q.dw*d^2+10*((q.k:ℝ)+q.dk)^3*q.dk+
      7*((q.k:ℝ)*q.dw+(q.w+q.dw:ℝ)*q.dk)*d^2 < 2*(q.margin:ℝ)*d^3 := by
    dsimp only [d]
    exact_mod_cast checks.1
  have second : 5*(2*(q.k:ℝ)+q.dk)*q.dk*d^2+
      7*((q.k:ℝ)*q.dw+(q.w+q.dw:ℝ)*q.dk)*d^2 < 2*(q.margin:ℝ)*d^3 := by
    dsimp only [d]
    exact_mod_cast checks.2
  apply riccati_tube_loss baseK baseW deltaK deltaW
  · apply (mul_le_mul_iff_of_pos_right (show 0<2*d^4 by positivity)).mp
    unfold val
    change ((2*((q.w:ℝ)/d)+(q.dw:ℝ)/d)*((q.dw:ℝ)/d)/2+
      5*((q.k:ℝ)/d+(q.dk:ℝ)/d)^3*((q.dk:ℝ)/d)+(7/2)*((q.k:ℝ)/d*((q.dw:ℝ)/d)+
      ((q.w:ℝ)/d+(q.dw:ℝ)/d)*((q.dk:ℝ)/d)))*(2*d^4) ≤ ((q.margin:ℝ)/d)*(2*d^4)
    convert first.le using 1 <;> field_simp [hd.ne']
    ring
  · apply (mul_le_mul_iff_of_pos_right (show 0<2*d^4 by positivity)).mp
    unfold val
    change ((5/2)*(2*((q.k:ℝ)/d)+(q.dk:ℝ)/d)*((q.dk:ℝ)/d)+(7/2)*((q.k:ℝ)/d*((q.dw:ℝ)/d)+
      ((q.w:ℝ)/d+(q.dw:ℝ)/d)*((q.dk:ℝ)/d)))*(2*d^4) ≤ ((q.margin:ℝ)/d)*(2*d^4)
    convert second.le using 1 <;> field_simp [hd.ne']

end MigrationGeometry.NormalJacobi.RiccatiRows
#print axioms MigrationGeometry.NormalJacobi.RiccatiRows.physical_coefficients
