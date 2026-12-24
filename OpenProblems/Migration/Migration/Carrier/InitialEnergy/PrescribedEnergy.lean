import Migration.Carrier.InitialEnergy.EnergySequence
import Migration.Carrier.LapEnergy

/-! # Fixed total length, signed turning and unbounded bending energy -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace InitialEnergy

section
open Gap Repeat Degree
variable {F : ℝ → ℝ → ℂ} {v : ℂ} {n : ℤ} {L B T u δ R : ℝ}

/-- A single placement and a signed cover. The gap ignores multiplicity,
whereas both energy and length count every traversal. -/
theorem place_signed (p : Evolution freeSpeed T F) (d : n≠0) (l : 0<L) (k : 0≤B)
    (w : Window v u (B*|(n:ℝ)|) δ (F 0) (F T)) (z : 0<δ) :
    ∃ R G, Evolution freeSpeed R G ∧ (∀ t∈Icc 0 R, Turns (G t) n) ∧
      (Embedded (G 0) ↔ |n|=1) ∧ length (G 0)=L ∧
      energy (G 0)*L=(n:ℝ)^2*(energy (F 0)*length (F 0)) ∧
      B*L < gap (-Complex.I) (G 0) (G R) ∧
      ∀ x, 0 < (G 0 x).im ∧ (G R x).im < -(B*L) := by
  let y := |(n:ℝ)|
  have a : 0<y := abs_pos.mpr (by exact_mod_cast d)
  have o := w.init.length_pos
  let c := (L/y)/length (F 0)
  have i : 0<c := div_pos (div_pos l a) o
  let S := place u i w.unit
  have b := S.transform p S.free
  have r : Window (-Complex.I) 0 (B*y) (c*δ) (S.transport F 0)
      (S.transport F (S.scale^4*T)) := by
    rw [Similarity.at_start,Similarity.at_end]
    exact w.horizontal i
  obtain ⟨m,j,f,s,h⟩ := choose_lap r.init d
  have q := free_laps b j
  have g : length (S.transport F 0) = L/y := by
    rw [Similarity.at_start,Similarity.length]
    exact div_mul_cancel₀ _ o.ne'
  have e : B*y*length (S.transport F 0) = B*L := by
    rw [g]
    field_simp
  have t := right_mem_Icc.mpr b.pos.le
  refine ⟨_,_,q,fun _ j => preserve q.slab (left_mem_Icc.mpr q.pos.le) s j,h,?_,?_,?_,?_⟩
  · rw [covers,lap_length r.init.per r.init.reg j,f,g,mul_div_cancel₀ _ a.ne']
  · have v := Gap.trace b.smooth (left_mem_Icc.mpr b.pos.le)
    rw [covers,lap_energy r.init.per (v.of_le (by decide)) r.init.regular j,
      f,Similarity.at_start,Similarity.energy,←sq_abs (n:ℝ)]
    change y * (c⁻¹ * energy (F 0)) * L = y^2 * (energy (F 0)*length (F 0))
    unfold c
    field_simp
  · rw [covers,covers,lap_gap r.init.per (b.per _ t) j,← e]
    exact (lt_add_of_pos_right _ (mul_pos i z)).trans r.strict
  intro x
  have h := above_below r (b.per _ t) (mul_nonneg k a.le) (mul_pos i z).le (m*x)
  rw [e] at h
  exact ⟨h.1,h.2.1.trans (neg_lt_neg (lt_add_of_pos_right _ (mul_pos i z)))⟩

end

/-! ## An energy sequence shared by all length normalizations -/

section
open Gap Repeat Degree
variable {F : ℝ → ℝ → ℂ} {v : ℂ} {n : ℤ} {L B T u δ R : ℝ}

/-- Keep a positive strict margin for perturbations of the equation.
The factor from the prescribed covering number is counted in advance. -/
theorem windows (d : n≠0) (B : ℝ) :
    ∃ (T : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℂ) (K : ℕ → ℝ) (C : ℝ),
      0<C ∧ (n:ℝ)^2*(stress*drift*(2*π)^2) ≤ C ∧
      Tendsto (fun i => K i/(i:ℝ)^2) atTop (𝓝 C) ∧ Tendsto K atTop atTop ∧
      (∀ i, K i=(n:ℝ)^2*(energy (F i 0)*length (F i 0))) ∧
      ∀ᶠ i in atTop, ∃ u δ, 0<δ ∧ Evolution freeSpeed (T i) (F i) ∧
        Window Complex.I u (B*|(n:ℝ)|) δ (F i 0) (F i (T i)) := by
  have y : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast d)
  obtain ⟨Y,_,_,s⟩ := WeightedOval.exists_switch
  obtain ⟨α,T,F,h,_,r,l,e,a,b,_,q⟩ := sequences s (B*|(n:ℝ)|)
  rw [square_mean,show drift/2 * (2*stress*drift) = stress*drift^2 by ring] at e
  refine ⟨T,F,fun i => (n:ℝ)^2*(energy (F i 0)*length (F i 0)),_,
    mul_pos y (mul_pos a b),mul_le_mul_of_nonneg_left (coefficient_floor h) y.le,
    ?_,tendsto_const_nhds.pos_mul_atTop y q,fun _ => rfl,r⟩
  apply ((e.mul l).const_mul ((n:ℝ)^2)).congr'
  exact Eventually.of_forall fun i => by ring

theorem all_lengths (d : n≠0) (k : 0≤B) :
    ∃ (K : ℕ → ℝ) (C : ℝ),
      0<C ∧ (n:ℝ)^2*(stress*drift*(2*π)^2) ≤ C ∧
      Tendsto (fun i => K i/(i:ℝ)^2) atTop (𝓝 C) ∧ Tendsto K atTop atTop ∧
      ∀ᶠ i in atTop, ∀ L : ℝ, 0<L →
        ∃ T F, Evolution freeSpeed T F ∧ (∀ t∈Icc 0 T, Turns (F t) n) ∧
          (Embedded (F 0) ↔ |n|=1) ∧ length (F 0)=L ∧ energy (F 0)*L=K i ∧
          B*L < gap (-Complex.I) (F 0) (F T) ∧
          ∀ x, 0 < (F 0 x).im ∧ (F T x).im < -(B*L) := by
  obtain ⟨_,_,K,C,a,b,e,r,g,w⟩ := windows d B
  refine ⟨K,C,a,b,e,r,?_⟩
  filter_upwards [w] with i h L l
  obtain ⟨_,_,z,p,v⟩ := h
  rw [g]
  exact place_signed p d l k v z

end

/-! ## Simultaneous energy and separation thresholds for either orientation -/

section
open Gap Repeat Degree
variable {F : ℝ → ℝ → ℂ} {v : ℂ} {n : ℤ} {L B T u δ R : ℝ}

theorem oriented (d : |n|=1) (l : 0<L) (R H : ℝ) :
    ∃ T r F, Evolution freeSpeed T F ∧ r∈Ioo 0 T ∧
      (∀ t∈Icc 0 r, Embedded (F t)) ∧ (∀ t∈Icc 0 T, Turns (F t) n) ∧
      length (F 0)=L ∧ H < energy (F 0) ∧ R < gap (-Complex.I) (F 0) (F T) ∧
      ∀ x, 0 < (F 0 x).im ∧ (F T x).im < -max R 0 := by
  have a : n≠0 := fun e => by simp [e] at d
  obtain ⟨_,_,_,_,_,v,w⟩ := all_lengths a (by positivity : 0≤max R 0/L)
  obtain ⟨_,j,h⟩ := (w.and (v.eventually (eventually_gt_atTop (H*L)))).exists
  obtain ⟨T,F,m,i,u,z,b,f,q⟩ := j L l
  obtain ⟨r,t,e⟩ := WeightedOval.early m (u.mpr d)
  rw [div_mul_cancel₀ _ l.ne'] at f q
  rw [←b] at h
  exact ⟨T,r,F,m,t,e,i,z,lt_of_mul_lt_mul_right h l.le,(le_max_left ..).trans_lt f,q⟩

end

end InitialEnergy

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.InitialEnergy.place_signed
#print axioms MigrationGeometry.Carrier.InitialEnergy.windows
#print axioms MigrationGeometry.Carrier.InitialEnergy.all_lengths
#print axioms MigrationGeometry.Carrier.InitialEnergy.oriented
