import GaleParityTarget
open LinearMap Module
namespace F18

theorem parityClaim : ParityClaim := by
  classical
  intro K V W _ _ _ _ _ _ _ f C descend sep skew
  obtain ⟨R,hR⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have via (x : V) : C (R (f.rangeRestrict x)) = C x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply descend
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.ext_iff.mp hR (f.rangeRestrict x))
  have inj : ker (C.comp R).flip = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro g h
    apply sep
    intro x
    rw [← via x]
    exact LinearMap.ext_iff.mp h (f.rangeRestrict x)
  have bound : finrank K W ≤ finrank K (range f) := by
    have sz : finrank K W ≤ finrank K (Module.Dual K (range f)) :=
      LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp inj)
    exact sz.trans_eq Subspace.dual_finrank_eq
  have full := Submodule.eq_top_of_finrank_eq ((range f).finrank_le.antisymm bound)
  refine ⟨LinearMap.range_eq_top.mp full,?_⟩
  obtain ⟨S,hS⟩ := f.exists_rightInverse_of_surjective full
  have sec (w : W) : f (S w) = w := LinearMap.ext_iff.mp hS w
  have lift (x : V) : C (S (f x)) = C x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply descend
    rw [LinearMap.mem_ker,map_sub,sec,sub_self]
  let e := Module.finBasis K W
  let M : Matrix (Fin (finrank K W)) (Fin (finrank K W)) K :=
    Matrix.of fun i j => C (S (e i)) (e j)
  have mi : Function.Injective M.mulVec := by
    intro x y h
    apply e.equivFun.symm.injective
    apply sub_eq_zero.mp
    apply sep
    intro v
    rw [← lift v]
    have z : (C.comp S).flip (e.equivFun.symm x - e.equivFun.symm y) = 0 := by
      apply e.ext
      intro i
      change C (S (e i)) (e.equivFun.symm x - e.equivFun.symm y) = 0
      rw [map_sub,sub_eq_zero]
      simpa only [M,Matrix.mulVec,dotProduct,Matrix.of_apply,Basis.equivFun_symm_apply,
        map_sum,map_smul,smul_eq_mul,mul_comm] using congrFun h i
    exact LinearMap.ext_iff.mp z (f v)
  have ne := (M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp mi)).ne_zero
  have alt : M.transpose = -M := by
    ext i j
    have u := skew (S (e j)) (S (e i))
    rw [sec,sec] at u
    exact eq_neg_of_add_eq_zero_left u
  apply Nat.not_odd_iff_even.mp
  intro odd
  have diff := Matrix.det_transpose M
  rw [alt,Matrix.det_neg,Fintype.card_fin,odd.neg_one_pow,neg_one_mul] at diff
  have nz : (2 : K) * M.det ≠ 0 := mul_ne_zero (NeZero.ne _) ne
  apply nz
  rw [two_mul]
  exact neg_eq_iff_add_eq_zero.mp diff

end F18
