theory Central_Steps
  imports Stable_Algebras Noiseless_Form
begin

section \<open>Steps that add central elements\<close>

lemma generated_corner: "corner_algebra (mat 1) (generated_algebra S)"
  using generated_algebra_algebra[of S] by (simp add: corner_algebra_def matrix_algebra_def)

lemma generated_algebra_mono: "S \<subseteq> T \<Longrightarrow> generated_algebra S \<subseteq> generated_algebra T"
  by (auto simp: generated_algebra_def)

text \<open>The number of orthogonal projections is the largest dimension of a commutative *-closed subspace.\<close>

lemma projection_number_commuting:
  assumes B: "corner_algebra p \<B>"
  shows "\<exists>D. mspace.subspace D \<and> D \<subseteq> \<B> \<and> star_closed D \<and> (\<forall>x\<in>D. \<forall>y\<in>D. x ** y = y ** x) \<and> mspace.dim D = projection_number \<B>"
proof -
  obtain P where P: "projection_family \<B> P" "card P = projection_number \<B>" using largest_family by blast
  note D = projection_familyD[OF P(1)]
  let ?D = "mspace.span P"
  have "e ** f = f ** e" if "e \<in> P" "f \<in> P" for e f using D(6)[OF that] D(6)[OF that(2,1)] by (cases "e = f") simp_all
  hence "P \<subseteq> commutant P" by (auto simp: commutant_def)
  hence "?D \<subseteq> commutant P" using commutant_algebra[of P] by (intro mspace.span_minimal) (auto simp: matrix_algebra_def)
  hence "P \<subseteq> commutant ?D" by (auto simp: commutant_def)
  hence "?D \<subseteq> commutant ?D" using commutant_algebra[of ?D] by (intro mspace.span_minimal) (auto simp: matrix_algebra_def)
  hence "\<forall>x\<in>?D. \<forall>y\<in>?D. x ** y = y ** x" by (auto simp: commutant_def)
  moreover have "adj x \<in> ?D" if "x \<in> ?D" for x
    by (rule map_into_span[where f = adj and g = cnj, OF _ _ that]) (simp_all add: adj_add mult_mscale D(4) mspace.span_base)
  hence "star_closed ?D" by (simp add: star_closed_def)
  moreover have "?D \<subseteq> \<B>" by (rule mspace.span_minimal[OF D(2) corner_algebraD(1)[OF B]])
  moreover have "mspace.dim ?D = projection_number \<B>" using mspace.dim_eq_card_independent[OF independent_projection_family[OF P(1)]] P(2) by simp
  ultimately show ?thesis by (intro exI[of _ ?D]) simp
qed

lemma quotient_dims:
  assumes Z: "mspace.subspace Z" and U: "mspace.subspace U" "U \<subseteq> Z" and S: "mspace.subspace S"
  shows "mspace.dim U + mspace.dim (S \<inter> Z) \<le> mspace.dim Z + mspace.dim (S \<inter> U)"
proof -
  have SZ: "mspace.subspace (S \<inter> Z)" by (rule mspace.subspace_inter[OF S Z])
  have "mspace.dim {x + y |x y. x \<in> U \<and> y \<in> S \<inter> Z} \<le> mspace.dim Z"
    using U(2) mspace.subspace_add[OF Z] by (intro mspace.dim_subset) auto
  moreover have "U \<inter> (S \<inter> Z) = S \<inter> U" using U(2) by blast
  ultimately show ?thesis using mspace.dim_sums_Int[OF U(1) SZ] by simp
qed

theorem central_steps:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  defines "\<A> \<equiv> \<lambda>k. generated_algebra (power_system A k)"
  defines "c \<equiv> \<lambda>k. int (mspace.dim (power_system A (Suc k) \<inter> centre (\<A> (Suc k)))) - int (mspace.dim (power_system A k \<inter> centre (\<A> (Suc k))))"
  assumes ch: "channel A"
  shows "(\<Sum>k<n. c k) \<le> int (projection_number (\<A> n)) - 1" and "projection_number (\<A> n) \<le> CARD('d)"
proof -
  have co: "corner_algebra (mat 1) (\<A> k)" for k unfolding \<A>_def by (rule generated_corner)
  have SA: "power_system A k \<subseteq> \<A> k" for k unfolding \<A>_def by (rule generated_algebra_algebra(3))
  have inc: "\<A> k \<subseteq> \<A> (Suc k)" for k unfolding \<A>_def by (rule generated_algebra_mono[OF power_system_Suc[OF ch]])
  note sS = subspace_power_system[of A]
  define \<delta> where "\<delta> k = int (mspace.dim (centre (\<A> k))) - int (mspace.dim (power_system A k \<inter> centre (\<A> k)))" for k
  have step: "\<delta> (Suc k) \<le> \<delta> k + int (projection_number (\<A> (Suc k))) - int (projection_number (\<A> k)) - c k" for k
  proof -
    let ?Z = "centre (\<A> (Suc k))"
    have 1: "projection_number (\<A> k) + mspace.dim ?Z \<le> projection_number (\<A> (Suc k)) + mspace.dim (?Z \<inter> \<A> k)"
      by (rule centre_growth[OF co co inc])
    have U: "mspace.subspace (?Z \<inter> \<A> k)" by (rule mspace.subspace_inter[OF subspace_centre[OF co] corner_algebraD(1)[OF co]])
    have "?Z \<inter> \<A> k \<subseteq> centre (\<A> k)" using inc by (auto simp: centre_def commutant_def)
    from quotient_dims[OF subspace_centre[OF co] U this sS, of k]
    have 2: "mspace.dim (?Z \<inter> \<A> k) + mspace.dim (power_system A k \<inter> centre (\<A> k)) \<le> mspace.dim (centre (\<A> k)) + mspace.dim (power_system A k \<inter> (?Z \<inter> \<A> k))" .
    have "power_system A k \<inter> (?Z \<inter> \<A> k) = power_system A k \<inter> ?Z" using SA by blast
    thus ?thesis using 1 2 unfolding \<delta>_def c_def by simp
  qed
  have "\<delta> n + (\<Sum>k<n. c k) \<le> \<delta> 0 + int (projection_number (\<A> n)) - int (projection_number (\<A> 0))"
  proof (induction n)
    case (Suc n) thus ?case using step[of n] by simp
  qed simp
  moreover have "\<delta> n \<ge> 0" unfolding \<delta>_def using mspace.dim_subset[of "power_system A n \<inter> centre (\<A> n)" "centre (\<A> n)"] by simp
  moreover have "\<delta> 0 = 0"
  proof -
    have "\<A> 0 \<subseteq> power_system A 0"
    proof -
      have "mspace.span {mat 1} \<in> {\<A>. matrix_algebra \<A> \<and> star_closed \<A> \<and> power_system A 0 \<subseteq> \<A>}"
      proof -
        have "X ** Y \<in> mspace.span {mat 1}" "adj X \<in> mspace.span {mat 1}" if "X \<in> mspace.span {mat 1}" "Y \<in> mspace.span {mat 1}" for X Y :: "complex ^ 'd ^ 'd"
          using that unfolding mspace.span_singleton by (auto simp: mult_mscale)
        thus ?thesis by (simp add: matrix_algebra_def star_closed_def mspace.span_base)
      qed
      thus ?thesis unfolding \<A>_def generated_algebra_def by (simp only: power_system.simps) blast
    qed
    hence "power_system A 0 \<inter> centre (\<A> 0) = centre (\<A> 0)" by (auto simp: centre_def)
    thus ?thesis by (simp add: \<delta>_def)
  qed
  moreover have "projection_number (\<A> 0) \<ge> 1"
  proof -
    obtain z :: 'd where True by blast
    have "(mat 1 :: complex ^ 'd ^ 'd) $ z $ z \<noteq> 0" by (simp add: mat_def)
    hence "(mat 1 :: complex ^ 'd ^ 'd) \<noteq> 0" by (metis zero_index)
    hence "projection_family (\<A> 0) {mat 1}" using corner_algebraD(4)[OF co[of 0]] by (simp add: projection_family_def)
    from card_le_projection_number[OF this] show ?thesis by simp
  qed
  ultimately show "(\<Sum>k<n. c k) \<le> int (projection_number (\<A> n)) - 1" by linarith
  obtain P where P: "projection_family (\<A> n) P" "card P = projection_number (\<A> n)" using largest_family by blast
  have "range (\<lambda>v :: complex ^ 'd. mat 1 *v v) = UNIV" by simp
  hence "range_dim (mat 1 :: complex ^ 'd ^ 'd) = CARD('d)" unfolding range_dim_def by (simp only: vec_dim_card)
  moreover have "card P \<le> range_dim (mat 1 :: complex ^ 'd ^ 'd)" by (rule card_projection_family[OF P(1)]) simp
  ultimately show "projection_number (\<A> n) \<le> CARD('d)" using P(2) by simp
qed

end
