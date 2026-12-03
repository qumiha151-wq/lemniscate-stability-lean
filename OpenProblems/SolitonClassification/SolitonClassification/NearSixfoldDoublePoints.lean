import SolitonClassification.DistinctMirrorRadii
import SolitonClassification.NearSixfoldRadius
import SolitonClassification.RationalSeamOrbit
import SolitonClassification.RationalSeamIntersections

noncomputable section
open Set Complex SolitonClassification.Rotating ClosedSimilarity.SixfoldSector
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

/-- A physical double value with material parameters different modulo the complete period. -/
def doubleValues (u : Triple) (T : ℝ) : Set ℂ :=
  {z | ∃ s t : ℝ, (s : AddCircle T) ≠ (t : AddCircle T) ∧
    Geometry.plotted u s=z ∧ Geometry.plotted u t=z}

theorem many_double_values {u : Triple} (hu : u∈box) {δ : ℝ}
    (root : residual δ u=0) {p q : ℕ} (cop : p.Coprime q) (hq : 0<q)
    (hol : (q:ℝ)*(2*δ)=(p:ℝ)*(2*Real.pi)) (small : δ<Real.pi) :
    ∃ f : Fin (p-1) × Fin q → doubleValues u ((q:ℝ)*(2*u 2)), Function.Injective f := by
  classical
  let T := (q:ℝ)*(2*u 2)
  let β (i : Fin (p-1)) := ((i.val+1:ℕ):ℝ)*Real.pi/q
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have qδ : (q:ℝ)*δ=(p:ℝ)*Real.pi := by linarith only [hol]
  have betarange (i : Fin (p-1)) : 0<β i ∧ β i<δ := by
    have lt : i.val+1<p := by omega
    refine ⟨div_pos (mul_pos (by positivity) Real.pi_pos) qr,?_⟩
    apply (div_lt_iff₀ qr).mpr
    rw [mul_comm δ, qδ]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast lt) Real.pi_pos
  have betamono : StrictMono β := by
    intro i j hij
    apply (div_lt_div_iff_of_pos_right qr).mpr
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast Nat.add_lt_add_right hij 1
  have witness (i : Fin (p-1)) : ∃ s t : ℝ, s∈Ioo 0 (u 2) ∧
      (phase (-(β i))*Geometry.plotted u s).im=0 ∧
      (s:AddCircle T)≠(t:AddCircle T) ∧ Geometry.plotted u s=Geometry.plotted u t := by
    obtain ⟨n,s,hs,line,diff,eq⟩ := intermediate_mirror_self_intersection hu root cop hq hol small
      (Nat.zero_lt_succ i.val) (by omega : i.val+1<p)
    refine ⟨s,-s+(n:ℝ)*(2*u 2),hs,line,diff,?_⟩
    rw [Geometry.plotted_coord,Geometry.plotted_coord]
    apply Complex.ext
    · exact congrArg Neg.neg (congrArg Prod.snd eq)
    · exact congrArg Prod.fst eq
  choose s t hs line diff same using witness
  have hc (i) : s i∈Icc 0 (u 2) := ⟨(hs i).1.le,(hs i).2.le⟩
  have sq (i) : ‖Geometry.plotted u (s i)‖^2=squaredRadius u (s i) := plotted_norm_squared ..
  have nz (i) : Geometry.plotted u (s i)≠0 := by
    intro e
    have b:=radial_decrease hu root (hc i) (show u 2∈Icc 0 (u 2) from
      ⟨(time_positive hu).le,le_rfl⟩) (hs i).2
    rw [←sq,e,norm_zero,zero_pow (by decide : 2≠0)] at b
    exact (show 0≤squaredRadius u (u 2) from add_nonneg (sq_nonneg _) (sq_nonneg _)).not_gt b
  let shift (j : Fin q) := (j.val:ℝ)*(2*u 2)
  have rotate (j : Fin q) (x : ℝ) :
      Geometry.plotted u (x+shift j)=phase ((j.val:ℝ)*(2*δ))*Geometry.plotted u x := by
    simpa only [shift,Int.cast_natCast] using plotted_int_shift hu root (j.val:ℤ) x
  let f (v : Fin (p-1) × Fin q) := Geometry.plotted u (s v.1+shift v.2)
  have mem (v : Fin (p-1) × Fin q) : f v∈doubleValues u T := by
    refine ⟨s v.1+shift v.2,t v.1+shift v.2,?_,rfl,?_⟩
    · simpa only [AddCircle.coe_add,ne_eq,add_left_inj] using diff v.1
    · dsimp only [f]
      rw [rotate,rotate,same]
  refine ⟨fun v => ⟨f v,mem v⟩,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  have val := congrArg Subtype.val eq
  change Geometry.plotted u (s i+shift j)=Geometry.plotted u (s k+shift l) at val
  have nrm:=congrArg (fun z : ℂ=>‖z‖) val
  have normstep (x : ℝ) (m : Fin q) : ‖Geometry.plotted u (x+shift m)‖=‖Geometry.plotted u x‖ := by
    simpa only [shift,Int.cast_natCast] using norm_plotted_int_shift hu root (m.val:ℤ) x
  change ‖Geometry.plotted u (s i+shift j)‖=‖Geometry.plotted u (s k+shift l)‖ at nrm
  rw [normstep,normstep] at nrm
  have ss : s i=s k := (radial_decrease hu root).injOn (hc i) (hc k)
    (by rw [←sq,←sq,nrm])
  have no (a b : Fin (p-1)) (lt : a<b) (sab : s a=s b) : False := by
    have d : β b-β a<Real.pi := by linarith [(betarange a).1,(betarange b).2]
    apply distinct_mirror_lines (betamono lt) d (nz a) (line a)
    rw [sab]
    exact line b
  have ik : i=k := by
    rcases lt_trichotomy i k with hi|he|hk
    · exact False.elim (no i k hi ss)
    · exact he
    · exact False.elim (no k i hk ss.symm)
  subst k
  have jl := nonzero_rotation_orbit_injective hu root cop hol (nz i) val
  exact Prod.ext rfl jl

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.many_double_values
