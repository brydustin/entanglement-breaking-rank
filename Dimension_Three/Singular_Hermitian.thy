theory Singular_Hermitian
  imports Kraus_Spaces
begin

hide_const (open) eucl.det

section \<open>A singular Hermitian matrix in a two-dimensional space\<close>

lemma hermitian_element:
  fixes S T :: "(complex ^ 'd::finite ^ 'd) set"
  assumes S: "mspace.subspace S" "\<And>X. X \<in> S \<Longrightarrow> adj X \<in> S" and T: "mspace.subspace T" and n: "\<not> S \<subseteq> T"
  shows "\<exists>H\<in>S. adj H = H \<and> H \<notin> T"
proof -
  obtain M where M: "M \<in> S" "M \<notin> T" using n by blast
  have M': "adj M \<in> S" by (rule S(2)[OF M(1)])
  let ?H = "M + adj M" and ?K = "mscale \<i> M + mscale (- \<i>) (adj M)"
  have HK: "?H \<in> S" "?K \<in> S" by (intro mspace.subspace_add[OF S(1)] mspace.subspace_scale[OF S(1)] M(1) M')+
  have h: "adj ?H = ?H" "adj ?K = ?K" unfolding adj_add mult_mscale adj_adj by (simp_all add: vec_eq_iff)
  have "M = mscale (1 / 2) ?H + mscale (- \<i> / 2) ?K" by (simp add: vec_eq_iff algebra_simps)
  hence "\<not> (?H \<in> T \<and> ?K \<in> T)" using M(2) mspace.subspace_add[OF T] mspace.subspace_scale[OF T] by metis
  thus ?thesis using HK h by blast
qed

lemma det_hermitian: "adj H = H \<Longrightarrow> Im (det H) = 0" for H :: "complex ^ 3 ^ 3"
proof -
  assume H: "adj H = H"
  have e: "cnj (H $ i $ j) = H $ j $ i" for i j by (rule hermitian_entry[OF H])
  have "cnj (det H) = det H" unfolding det_3 by (simp add: e)
  thus ?thesis by (simp add: complex_eq_iff)
qed

lemma kernel_of_singular: "det H = 0 \<Longrightarrow> \<exists>v. v \<noteq> 0 \<and> H *v v = 0" for H :: "complex ^ 3 ^ 3"
  using invertible_det_nz[of H] matrix_left_invertible_ker[of H] invertible_left_inverse[of H] by blast

lemma singular_hermitian_exists:
  fixes S :: "(complex ^ 3 ^ 3) set"
  assumes S: "mspace.subspace S" "\<And>X. X \<in> S \<Longrightarrow> adj X \<in> S" and d: "2 \<le> mspace.dim S"
  shows "\<exists>W\<in>S. W \<noteq> 0 \<and> adj W = W \<and> (\<exists>v. v \<noteq> 0 \<and> W *v v = 0)"
proof -
  have large: "\<not> S \<subseteq> mspace.span T" if "finite T" "card T \<le> 1" for T
  proof
    assume "S \<subseteq> mspace.span T"
    hence "mspace.dim S \<le> card T" by (rule mspace.dim_le_card) (rule that(1))
    thus False using d that(2) by simp
  qed
  obtain H where H: "H \<in> S" "adj H = H" "H \<notin> mspace.span {}" using hermitian_element[OF S mspace.subspace_span large, of "{}"] by auto
  obtain K where K: "K \<in> S" "adj K = K" "K \<notin> mspace.span {H}" using hermitian_element[OF S mspace.subspace_span large, of "{H}"] by auto
  have H0: "H \<noteq> 0" using H(3) by simp
  define Z where "Z t = mscale (of_real (cos t)) H + mscale (of_real (sin t)) K" for t :: real
  have ZS: "Z t \<in> S" for t unfolding Z_def by (intro mspace.subspace_add[OF S(1)] mspace.subspace_scale[OF S(1)] H(1) K(1))
  have Zh: "adj (Z t) = Z t" for t by (simp add: Z_def adj_add mult_mscale H(2) K(2))
  have Z0: "Z t \<noteq> 0" for t
  proof
    assume z: "Z t = 0"
    show False
    proof (cases "sin t = 0")
      case True
      hence "cos t \<noteq> 0" using sin_cos_squared_add[of t] by auto
      thus False using z True H0 by (auto simp: Z_def vec_eq_iff)
    next
      case False
      have "K = mscale (- of_real (cos t) / of_real (sin t)) H"
        unfolding vec_eq_iff
      proof (intro allI)
        fix i j
        have "of_real (cos t) * H $ i $ j + of_real (sin t) * K $ i $ j = 0" using arg_cong[OF z, of "\<lambda>M. M $ i $ j"] by (simp add: Z_def)
        hence "of_real (sin t) * K $ i $ j = - (of_real (cos t) * H $ i $ j)" by (simp add: eq_neg_iff_add_eq_0 add.commute)
        thus "K $ i $ j = mscale (- of_real (cos t) / of_real (sin t)) H $ i $ j" using False by (simp add: field_simps)
      qed
      hence "K \<in> mspace.span {H}" using mspace.span_scale[OF mspace.span_base[of H "{H}"]] by (simp only: singletonI)
      thus False using K(3) by blast
    qed
  qed
  have cont: "continuous_on {0..pi} (\<lambda>t. Re (det (Z t)))" unfolding det_3 Z_def by (simp, intro continuous_intros)
  have "det (Z pi) = - det (Z 0)" unfolding det_3 Z_def by (simp add: algebra_simps)
  hence ends: "Re (det (Z pi)) = - Re (det (Z 0))" by simp
  have "\<exists>t. 0 \<le> t \<and> t \<le> pi \<and> Re (det (Z t)) = 0"
  proof (cases "Re (det (Z 0)) \<le> 0")
    case True thus ?thesis using IVT'[of "\<lambda>t. Re (det (Z t))" 0 0 pi] ends cont by auto
  next
    case False thus ?thesis using IVT2'[of "\<lambda>t. Re (det (Z t))" pi 0 0] ends cont by auto
  qed
  then obtain t where "Re (det (Z t)) = 0" by blast
  hence "det (Z t) = 0" using det_hermitian[OF Zh[of t]] by (simp add: complex_eq_iff)
  thus ?thesis using kernel_of_singular ZS Z0 Zh by blast
qed

lemma difference_of_projections:
  fixes W :: "complex ^ 3 ^ 3"
  assumes W: "W \<noteq> 0" "adj W = W" "trace W = 0" and v: "v \<noteq> 0" "W *v v = 0"
  shows "\<exists>a b r. r \<noteq> 0 \<and> cinner a a = 1 \<and> cinner b b = 1 \<and> cinner a b = 0 \<and> W = mscale r (outer a a - outer b b)"
proof -
  obtain U :: "complex ^ 3 ^ 3" and l :: "3 \<Rightarrow> real" where U: "adj U ** U = mat 1" and WU: "W = diagonal_in U (\<lambda>i. of_real (l i))"
    using spectral_form[OF W(2)] by blast
  define u where "u i = U *v axis i 1" for i
  have uu: "cinner (u i) (u j) = (if i = j then 1 else 0)" for i j unfolding u_def by (rule unitary_columns[OF U])
  have sum: "W = (\<Sum>i\<in>UNIV. mscale (of_real (l i)) (outer (u i) (u i)))" unfolding WU diagonal_in_def u_def ..
  have "trace W = (\<Sum>i\<in>UNIV. of_real (l i))"
    unfolding sum by (simp add: hs_one[symmetric] hs_sum_right hs_mscale) (simp add: hs_one trace_outer uu)
  hence "complex_of_real (l 1 + l 2 + l 3) = 0" using W(3) by (simp add: sum_3)
  hence tr: "l 1 + l 2 + l 3 = 0" by (simp only: of_real_eq_0_iff)
  have "\<exists>k. l k = 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence l: "l i \<noteq> 0" for i by blast
    have "diagonal_in U (\<lambda>i. 1 / of_real (l i)) ** W = mat 1" unfolding WU diagonal_in_algebra(1)[OF U] using l by (simp add: diagonal_in_algebra(2)[OF U])
    hence "v = diagonal_in U (\<lambda>i. 1 / of_real (l i)) *v (W *v v)" by (simp add: matrix_vector_mul_assoc)
    thus False using v by simp
  qed
  then obtain k where k: "l k = 0" by blast
  have two: "\<exists>i j. i \<noteq> j \<and> l j = - l i \<and> W = mscale (of_real (l i)) (outer (u i) (u i)) + mscale (of_real (l j)) (outer (u j) (u j))"
  proof -
    consider "k = 1" | "k = 2" | "k = 3" using exhaust_3 by blast
    thus ?thesis
    proof cases
      case 1 thus ?thesis using k tr unfolding sum sum_3 by (intro exI[of _ 2] exI[of _ 3]) (simp add: mspace.scale_zero_left vec_eq_iff)
    next
      case 2 thus ?thesis using k tr unfolding sum sum_3 by (intro exI[of _ 1] exI[of _ 3]) (simp add: vec_eq_iff)
    next
      case 3 thus ?thesis using k tr unfolding sum sum_3 by (intro exI[of _ 1] exI[of _ 2]) (simp add: vec_eq_iff)
    qed
  qed
  then obtain i j where ij: "i \<noteq> j" "l j = - l i" "W = mscale (of_real (l i)) (outer (u i) (u i)) + mscale (of_real (l j)) (outer (u j) (u j))" by blast
  have W': "W = mscale (of_real (l i)) (outer (u i) (u i) - outer (u j) (u j))" unfolding ij(3) ij(2) by (simp add: vec_eq_iff algebra_simps)
  have "l i \<noteq> 0" using W(1) W' by (auto simp: vec_eq_iff)
  thus ?thesis using W' uu ij(1) by (intro exI[of _ "u i"] exI[of _ "u j"] exI[of _ "of_real (l i)"]) simp
qed

end
