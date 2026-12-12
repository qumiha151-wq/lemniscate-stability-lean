import Migration.EnergyRow

/-! Algebra of the per-time packed evaluations, including convolution of
Laurent series whose spatial exponents may be negative. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit
set_option maxHeartbeats 1200000

def weight (j : ℤ) (n w : ℕ) (a : Index) : ℂ :=
  if a.1=j then ↑(((2:ℝ)^w)^(exponent n a)) else 0

theorem pack_eq (p : Series) (j : ℤ) (n w : ℕ) :
    pack p j n w = p.sum fun a z => z*weight j n w a := by
  unfold pack Finsupp.sum
  apply Finset.sum_congr rfl
  intro a _
  by_cases e : a.1=j <;> simp [part,weight,e]

theorem pack_add (p q : Series) (j : ℤ) (n w : ℕ) :
    pack (p+q) j n w = pack p j n w + pack q j n w := by
  simp only [pack_eq]
  exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])

theorem pack_sub (p q : Series) (j : ℤ) (n w : ℕ) :
    pack (p-q) j n w = pack p j n w - pack q j n w := by
  rw [eq_sub_iff_add_eq,←pack_add,sub_add_cancel]

theorem pack_single (a : Index) (z : ℂ) (j : ℤ) (n w : ℕ) :
    pack (Finsupp.single a z) j n w = z*weight j n w a := by
  rw [pack_eq,Finsupp.sum_single_index (by simp)]

theorem pack_scale (p : Series) (c : ℂ) (j : ℤ) (n w : ℕ) :
    pack (scale c p) j n w = c*pack p j n w := by
  rw [pack_eq,pack_eq,scale,twist,Finsupp.sum_sum_index (by simp) (by simp [add_mul]),
    Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro a _
  rw [Finsupp.sum_single_index (by simp)]
  exact mul_assoc _ _ _

theorem pack_product {p q : Series} {n m : ℕ} {J K : ℤ}
    (hp : Box J n p) (hq : Box K m q) (j : ℤ) (w : ℕ) :
    pack (convolve p q) j (n+m) w =
    ∑ i ∈ Finset.Icc (-J) J, pack p i n w * pack q (j-i) m w := by
  simp only [pack_eq,convolve]
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
  simp only [Finsupp.sum]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm (s:=Finset.Icc (-J) J)]
  apply Finset.sum_congr rfl
  intro a ha
  change (q.sum (fun b z => Finsupp.single (a+b) (p a*z))).sum
      (fun k z => z*weight j (n+m) w k) = _
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul]),
    Finset.sum_comm (s:=Finset.Icc (-J) J)]
  apply Finset.sum_congr rfl
  intro b hb
  dsimp only
  have aj := Finset.mem_Icc.mpr (abs_le.mp (hp a ha).1)
  rw [Finsupp.sum_single_index (by simp),Finset.sum_eq_single_of_mem a.1 aj]
  · have e : exponent (n+m) (a+b)=exponent n a+exponent m b := by
      have x := abs_le.mp (hp a ha).2
      have y := abs_le.mp (hq b hb).2
      simp only [exponent,Prod.snd_add]
      omega
    by_cases u : a.1+b.1=j
    · have t : b.1=j-a.1 := by omega
      simp only [weight,Prod.fst_add,if_pos u,if_true,if_pos t,e,pow_add,Complex.ofReal_mul]
      ring
    · have t : b.1≠j-a.1 := by omega
      simp [weight,u,t]
  · intro i _ hi
    simp [weight,Ne.symm hi]

theorem split_energy {p : Series} {J N : ℤ} (hp : Box J N p) :
    squareMass p = ∑ j ∈ Finset.Icc (-J) J, rowEnergy p j := by
  unfold squareMass Finsupp.sum rowEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single_of_mem a.1 (Finset.mem_Icc.mpr (abs_le.mp (hp a ha).1))]
  · simp [part]
  · intro i _ hi
    simp [part,Ne.symm hi]

theorem square_scale (p : Series) (c : ℝ) :
    squareMass (scale c p) = c^2*squareMass p := by
  have sub : (scale c p).support ⊆ p.support := by
    intro k
    contrapose!
    simp only [Finsupp.notMem_support_iff,scale,twist_apply]
    intro e
    simp [e]
  rw [squareMass,Finsupp.sum_of_support_subset _ sub _ (by simp),squareMass,Finsupp.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [scale,twist_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

end MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit
#print axioms MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit.pack_product
#print axioms MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit.split_energy
