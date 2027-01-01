theory Protected_Planes
  imports Singular_Hermitian
begin

section \<open>Reducible systems and protected planes in dimension three\<close>

text \<open>$S_1$ is reducible if it commutes with the projection onto some line $\mathbb Cu$. This means $\mathcal Ku\perp\mathcal Ku^\perp$.\<close>

definition reducible :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> bool" where
  "reducible A \<longleftrightarrow> (\<exists>u. u \<noteq> 0 \<and> (\<forall>v. cinner u v = 0 \<longrightarrow> separated A u v))"

lemma spanned_by_two:
  fixes u v1 v2 v :: "complex ^ 3"
  assumes u: "u \<noteq> 0" and o: "cinner u v1 = 0" "cinner u v2 = 0" "cinner u v = 0" and i: "v1 \<noteq> 0" "\<And>c. v2 \<noteq> c *s v1"
  shows "\<exists>b c. v = b *s v1 + c *s v2"
proof -
  have sp: "vec.span {v1, v2, v} \<subseteq> {w. cinner u w = 0}"
    by (rule vec.span_minimal) (auto simp: o vec.subspace_def cinner_plus cinner_scale_right)
  have "u \<notin> vec.span {v1, v2, v}"
  proof
    assume "u \<in> vec.span {v1, v2, v}"
    hence "cinner u u = 0" using sp by blast
    thus False using u by (simp add: cinner_self_norm)
  qed
  hence u1: "u \<notin> vec.span {v2, v1, v}" by (simp add: insert_commute)
  have i2: "vec.independent {v2, v1}" and ne: "v2 \<noteq> v1"
  proof -
    show "v2 \<noteq> v1" using i(2)[of 1] by simp
    have "v2 \<notin> vec.span {v1}" using i(2) by (auto simp: vec.span_singleton)
    thus "vec.independent {v2, v1}" using i(1) by (simp add: vec.independent_insert)
  qed
  have "v \<in> vec.span {v2, v1}"
  proof (rule ccontr)
    assume n: "v \<notin> vec.span {v2, v1}"
    hence i3: "vec.independent {v, v2, v1}" and v: "v \<noteq> v2" "v \<noteq> v1" using i2 vec.span_base[of _ "{v2, v1}"] by (auto simp: vec.independent_insert)
    have u2: "u \<notin> vec.span {v, v2, v1}" using u1 by (simp add: insert_commute)
    hence i4: "vec.independent {u, v, v2, v1}" and "u \<noteq> v" "u \<noteq> v2" "u \<noteq> v1" using i3 vec.span_base[of _ "{v, v2, v1}"] by (auto simp: vec.independent_insert)
    hence "card {u, v, v2, v1} = 4" using v ne by simp
    moreover have "card {u, v, v2, v1} \<le> vec.dim (UNIV :: (complex ^ 3) set)"
      by (rule vec.independent_card_le_dim[OF subset_UNIV i4])
    ultimately show False unfolding vec_dim_card by simp
  qed
  then obtain c b where "v = c *s v2 + b *s v1" by (auto simp: vec.span_breakdown_eq vec.span_singleton) (metis add.commute diff_add_cancel)
  thus ?thesis by (intro exI[of _ b] exI[of _ c]) (simp add: add.commute)
qed

lemma reducible_from_two:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and u: "u \<noteq> 0" and s: "separated A u v1" "separated A u v2" and i: "v1 \<noteq> 0" "\<And>c. v2 \<noteq> c *s v1"
  shows "reducible A"
  unfolding reducible_def
proof (intro exI[of _ u] conjI allI impI u)
  fix v assume "cinner u v = 0"
  then obtain b c where "v = b *s v1 + c *s v2"
    using spanned_by_two[OF u separated_orthogonal[OF ch s(1)] separated_orthogonal[OF ch s(2)] _ i] by blast
  thus "separated A u v" using separated_combination[OF s] by simp
qed

lemma third_vector:
  fixes a b :: "complex ^ 3"
  assumes "cinner a a = 1" "cinner b b = 1" "cinner a b = 0"
  shows "\<exists>c. cinner c c = 1 \<and> cinner a c = 0 \<and> cinner b c = 0 \<and> (\<forall>v. v = cinner a v *s a + cinner b v *s b + cinner c v *s c)"
proof -
  obtain U :: "complex ^ 3 ^ 3" where U: "adj U ** U = mat 1" "U *v axis 1 1 = a" "U *v axis 2 1 = b"
    using unitary_with_pair[OF _ assms, of 1 2] by auto
  let ?c = "U *v axis 3 1"
  have one: "mat 1 = outer a a + outer b b + outer ?c ?c"
    using diagonal_in_algebra(2)[OF U(1)] U(2,3) by (simp add: diagonal_in_def sum_3 vec_eq_iff)
  have "v = cinner a v *s a + cinner b v *s b + cinner ?c v *s ?c" for v
  proof -
    have "v = (outer a a + outer b b + outer ?c ?c) *v v" unfolding one[symmetric] by simp
    thus ?thesis by (simp add: matrix_vector_linear cinner_outer)
  qed
  thus ?thesis using unitary_columns[OF U(1), of 1 3] unitary_columns[OF U(1), of 2 3] unitary_columns[OF U(1), of 3 3] U(2,3)
    by (intro exI[of _ ?c]) simp
qed

lemma image_space_choice:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and f l :: "complex ^ 'd ^ 'd \<Rightarrow> complex"
  assumes f: "\<And>M N. f (M + N) = f M + f N" "\<And>c M. f (mscale c M) = c * f M"
    and l: "\<And>M N. l (M + N) = l M + l N" "\<And>c M. l (mscale c M) = c * l M"
    and o: "(\<Sum>i\<in>UNIV. cnj (l (A i)) * f (A i)) = 0" and z: "\<And>M. M \<in> kraus_space A \<Longrightarrow> l M = 0 \<Longrightarrow> f M = 0"
    and M: "M \<in> kraus_space A"
  shows "f M = 0"
proof -
  define D where "D = (\<Sum>i\<in>UNIV. mscale (cnj (f (A i))) (A i))"
  have D: "D \<in> kraus_space A" unfolding D_def by (intro mspace.subspace_sum[OF subspace_kraus_space] kraus_space_scale kraus_in_space)
  have f0: "f 0 = 0" "l 0 = 0" using f(2)[of 0 0] l(2)[of 0 0] by (simp_all add: mspace.scale_zero_left)
  have sums: "f (\<Sum>i\<in>I. F i) = (\<Sum>i\<in>I. f (F i))" "l (\<Sum>i\<in>I. F i) = (\<Sum>i\<in>I. l (F i))" if "finite I" for I and F :: "'k \<Rightarrow> complex ^ 'd ^ 'd"
    using that by (induction I rule: finite_induct) (simp_all add: f0 f l)
  have "l D = cnj (\<Sum>i\<in>UNIV. cnj (l (A i)) * f (A i))" unfolding D_def sums(2)[OF finite] l(2) by (simp add: mult.commute)
  hence "f D = 0" using o z[OF D] by simp
  hence "(\<Sum>i\<in>UNIV. cnj (f (A i)) * f (A i)) = 0" unfolding D_def sums(1)[OF finite] f(2) .
  hence "(\<Sum>i\<in>UNIV. of_real ((cmod (f (A i)))\<^sup>2)) = (0 :: complex)" by (simp only: complex_norm_square mult.commute)
  hence "(\<Sum>i\<in>UNIV. (cmod (f (A i)))\<^sup>2) = 0" unfolding of_real_sum[symmetric] by (simp only: of_real_eq_0_iff)
  hence fA: "f (A i) = 0" for i by (simp add: sum_nonneg_eq_0_iff)
  show ?thesis using M by (induction rule: kraus_space_induct) (simp_all add: f f0 fA)
qed

lemma traceless_in_plane:
  fixes W :: "complex ^ 3 ^ 3"
  assumes t: "trace W = 0" and p: "p \<noteq> 0" and q: "q \<noteq> 0" and o: "cinner p q = 0" and z: "W *v p = 0" "W *v q = 0" "adj W *v p = 0" "adj W *v q = 0"
  shows "W = 0"
proof -
  obtain r s :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R p) (r *\<^sub>R p) = 1" and s: "s \<noteq> 0" "cinner (s *\<^sub>R q) (s *\<^sub>R q) = 1"
    using unit_multiple[OF p] unit_multiple[OF q] by blast
  let ?p = "r *\<^sub>R p" and ?q = "s *\<^sub>R q"
  have "cinner ?p ?q = 0" using o by (simp add: vec_scaleR cinner_scale_left cinner_scale_right)
  then obtain c where c: "cinner c c = 1" "cinner ?p c = 0" "cinner ?q c = 0" "\<And>v. v = cinner ?p v *s ?p + cinner ?q v *s ?q + cinner c v *s c"
    using third_vector[OF r(2) s(2)] by blast
  have zz: "W *v ?p = 0" "W *v ?q = 0" "adj W *v ?p = 0" "adj W *v ?q = 0" using z by (simp_all add: vec_scaleR matrix_vector_linear)
  have Wv: "W *v v = cinner c v *s (W *v c)" for v by (subst c(4)[of v]) (simp add: matrix_vector_linear zz)
  have "cinner ?p (W *v c) = 0" "cinner ?q (W *v c) = 0" using zz(3,4) cinner_adj_left[of W _ c] by (metis cinner_zero(1))+
  hence Wc: "W *v c = cinner c (W *v c) *s c" using c(4)[of "W *v c"] by simp
  let ?k = "cinner c (W *v c)"
  have W: "W = mscale ?k (outer c c)"
  proof (rule matrix_eq[THEN iffD2], rule allI)
    fix v show "W *v v = mscale ?k (outer c c) *v v" by (subst Wv, subst Wc) (simp add: matrix_vector_linear cinner_outer vec_eq_iff)
  qed
  have "trace W = ?k" by (subst W) (simp add: hs_one[symmetric] hs_mscale, simp add: hs_one trace_outer c(1))
  hence "?k = 0" using t by simp
  thus ?thesis using W by (simp add: vec_eq_iff)
qed

text \<open>If $M|_R=\lambda(M)X$ for all $M\in\mathcal K$ on a plane $R$, then $S_1$ is reducible or the sequence stops at once.\<close>

lemma protected_plane:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and ab: "cinner a a = 1" "cinner b b = 1" "cinner a b = 0"
    and l: "\<And>M N. l (M + N) = l M + l N" "\<And>c M. l (mscale c M) = c * l M"
    and im: "\<And>M. M \<in> kraus_space A \<Longrightarrow> M *v a = l M *s \<alpha>" "\<And>M. M \<in> kraus_space A \<Longrightarrow> M *v b = l M *s \<beta>"
  shows "reducible A \<or> complement A 2 = complement A 1 \<or> complement A 2 = {0}"
proof -
  define s :: complex where "s = (\<Sum>i\<in>UNIV. cnj (l (A i)) * l (A i))"
  have gram: "cinner a a = s * cinner \<alpha> \<alpha>" "cinner b b = s * cinner \<beta> \<beta>" "cinner a b = s * cinner \<alpha> \<beta>"
  proof -
    have g: "(\<Sum>i\<in>UNIV. cinner (l (A i) *s p) (l (A i) *s q)) = s * cinner p q" for p q :: "complex ^ 3"
      unfolding s_def sum_distrib_right by (rule sum.cong) (simp_all add: cinner_scale_left cinner_scale_right)
    show "cinner a a = s * cinner \<alpha> \<alpha>" using channel_columns[OF ch, of a a] unfolding im(1)[OF kraus_in_space] g by simp
    show "cinner b b = s * cinner \<beta> \<beta>" using channel_columns[OF ch, of b b] unfolding im(2)[OF kraus_in_space] g by simp
    show "cinner a b = s * cinner \<alpha> \<beta>" using channel_columns[OF ch, of a b] unfolding im(1)[OF kraus_in_space] im(2)[OF kraus_in_space] g by simp
  qed
  have s: "s \<noteq> 0" using gram(1) ab(1) by auto
  have ba: "cinner b a = 0" using ab(3) by (rule cinner_zero_flip)
  have oo: "cinner \<alpha> \<beta> = 0" using gram(3) ab(3) s by simp
  have oo': "cinner \<beta> \<alpha> = 0" using oo by (rule cinner_zero_flip)
  have eq: "cinner \<alpha> \<alpha> = cinner \<beta> \<beta>" using gram(1,2) ab(1,2) s by (metis mult_cancel_left)
  have a0: "cinner \<alpha> \<alpha> \<noteq> 0" using gram(1) ab(1) by auto
  obtain \<rho> where \<rho>: "cinner \<rho> \<rho> = 1" "cinner a \<rho> = 0" "cinner b \<rho> = 0" "\<And>v. v = cinner a v *s a + cinner b v *s b + cinner \<rho> v *s \<rho>"
    using third_vector[OF ab] by blast
  have \<rho>': "cinner \<rho> a = 0" "cinner \<rho> b = 0" using \<rho>(2,3) by (auto intro: cinner_zero_flip)
  have \<rho>0: "\<rho> \<noteq> 0" using \<rho>(1) by auto
  let ?K = "kraus_space A" and ?f = "\<lambda>N. cinner \<alpha> (N *v \<rho>)" and ?g = "\<lambda>N. cinner \<beta> (N *v \<rho>)"
  have fl: "?f (M + N) = ?f M + ?f N" "?f (mscale c M) = c * ?f M" "?g (M + N) = ?g M + ?g N" "?g (mscale c M) = c * ?g M" for M N c
    by (simp_all add: matrix_vector_linear cinner_plus cinner_scale_right)
  have o: "(\<Sum>i\<in>UNIV. cnj (l (A i)) * ?f (A i)) = 0" "(\<Sum>i\<in>UNIV. cnj (l (A i)) * ?g (A i)) = 0"
  proof -
    have "(\<Sum>i\<in>UNIV. cinner (A i *v a) (A i *v \<rho>)) = 0" "(\<Sum>i\<in>UNIV. cinner (A i *v b) (A i *v \<rho>)) = 0"
      unfolding channel_columns[OF ch] by (simp_all add: \<rho>(2,3))
    thus "(\<Sum>i\<in>UNIV. cnj (l (A i)) * ?f (A i)) = 0" "(\<Sum>i\<in>UNIV. cnj (l (A i)) * ?g (A i)) = 0"
      unfolding im[OF kraus_in_space] cinner_scale_left .
  qed
  have red: "reducible A" if xy: "x \<noteq> 0 \<or> y \<noteq> 0" and z: "\<And>N. N \<in> ?K \<Longrightarrow> cnj x * ?f N + cnj y * ?g N = 0" for x y
  proof (rule reducible_from_two[OF ch])
    let ?u = "x *s a + y *s b" and ?w = "- cnj y *s a + cnj x *s b"
    have ca: "cinner a ?u = x" "cinner b ?u = y" "cinner a ?w = - cnj y" "cinner b ?w = cnj x" "cinner \<rho> ?w = 0"
      by (simp_all add: cinner_plus cinner_diff cinner_scale_right ab ba \<rho>')
    show "?u \<noteq> 0" using ca(1,2) xy by auto
    show "separated A ?u \<rho>" unfolding separated_def
    proof (intro ballI)
      fix M N assume "M \<in> ?K" "N \<in> ?K"
      hence "cinner (M *v ?u) (N *v \<rho>) = cnj (l M) * (cnj x * ?f N + cnj y * ?g N)"
        by (simp add: matrix_vector_linear im cinner_plus cinner_scale_left algebra_simps)
      thus "cinner (M *v ?u) (N *v \<rho>) = 0" using z \<open>N \<in> ?K\<close> by simp
    qed
    show "separated A ?u ?w" unfolding separated_def
    proof (intro ballI)
      fix M N assume "M \<in> ?K" "N \<in> ?K"
      hence "cinner (M *v ?u) (N *v ?w) = cnj (l M) * l N * (cnj x * cnj x * cinner \<alpha> \<beta> - cnj y * cnj y * cinner \<beta> \<alpha> - cnj x * cnj y * cinner \<alpha> \<alpha> + cnj x * cnj y * cinner \<beta> \<beta>)"
        by (simp add: matrix_vector_linear im cinner_plus cinner_diff cinner_scale_left cinner_scale_right algebra_simps)
      thus "cinner (M *v ?u) (N *v ?w) = 0" by (simp add: oo oo' eq)
    qed
    show "\<rho> \<noteq> 0" by (rule \<rho>0)
    fix c show "?w \<noteq> c *s \<rho>"
    proof
      assume w: "?w = c *s \<rho>"
      have "- cnj y = 0" "cnj x = 0" using arg_cong[OF w, of "cinner a"] arg_cong[OF w, of "cinner b"] unfolding ca by (simp_all add: cinner_scale_right \<rho>(2,3))
      thus False using xy by simp
    qed
  qed
  show ?thesis
  proof (cases "reducible A")
    case False
    let ?Z = "{M \<in> ?K. l M = 0}"
    have l0: "l 0 = 0" using l(2)[of 0 0] by (simp add: mspace.scale_zero_left)
    have K0: "mspace.subspace ?Z" using mspace.subspace_0[OF subspace_kraus_space] by (auto simp: mspace.subspace_def l l0 kraus_space_add kraus_space_scale)
    have none: "x = 0 \<and> y = 0" if h: "\<And>N. N \<in> ?Z \<Longrightarrow> cnj x * ?f N + cnj y * ?g N = 0" for x y
    proof (rule ccontr)
      assume n: "\<not> ?thesis"
      have "cnj x * ?f N + cnj y * ?g N = 0" if N: "N \<in> ?K" for N
      proof (rule image_space_choice[where l = l and f = "\<lambda>N. cnj x * ?f N + cnj y * ?g N", OF _ _ l _ _ N])
        have "(\<Sum>i\<in>UNIV. cnj (l (A i)) * (cnj x * ?f (A i) + cnj y * ?g (A i)))
            = cnj x * (\<Sum>i\<in>UNIV. cnj (l (A i)) * ?f (A i)) + cnj y * (\<Sum>i\<in>UNIV. cnj (l (A i)) * ?g (A i))"
          by (simp add: sum.distrib sum_distrib_left algebra_simps)
        thus "(\<Sum>i\<in>UNIV. cnj (l (A i)) * (cnj x * ?f (A i) + cnj y * ?g (A i))) = 0" using o by simp
      qed (use h in \<open>auto simp: fl cinner_plus algebra_simps\<close>)
      thus False using red[of x y] n False by blast
    qed
    obtain N1 where N1: "N1 \<in> ?K" "l N1 = 0" "?f N1 = 1" "?g N1 = 0"
    proof -
      from functional_split[OF K0, of ?f ?g] fl consider N where "N \<in> ?Z" "?f N = 1" "?g N = 0" | k where "\<forall>N\<in>?Z. ?f N = k * ?g N" by blast
      thus ?thesis
      proof cases
        case 1 thus ?thesis using that by blast
      next
        case 2 thus ?thesis using none[of 1 "- cnj k"] by simp
      qed
    qed
    obtain N2 where N2: "N2 \<in> ?K" "l N2 = 0" "?g N2 = 1" "?f N2 = 0"
    proof -
      from functional_split[OF K0, of ?g ?f] fl consider N where "N \<in> ?Z" "?g N = 1" "?f N = 0" | k where "\<forall>N\<in>?Z. ?g N = k * ?f N" by blast
      thus ?thesis
      proof cases
        case 1 thus ?thesis using that by blast
      next
        case 2 thus ?thesis using none[of "- cnj k" 1] by simp
      qed
    qed
    obtain M0 where M0: "M0 \<in> ?K" "l M0 = 1"
    proof -
      obtain M where M: "M \<in> ?K" "M *v a \<noteq> 0" using no_common_kernel[OF ch, of a] ab(1) by fastforce
      hence "l M \<noteq> 0" using im(1)[OF M(1)] by auto
      thus ?thesis using that[of "mscale (1 / l M) M"] M(1) by (simp add: l kraus_space_scale)
    qed
    have half: "adj W *v \<rho> = 0" if W: "W \<in> complement A 1" for W
    proof -
      have tr: "cinner (N *v (adj W *v \<rho>)) (M *v \<rho>) = 0" if M: "M \<in> ?K" "l M = 0" and N: "N \<in> ?K" for M N
      proof -
        have Mv: "M *v v = cinner \<rho> v *s (M *v \<rho>)" for v by (subst \<rho>(4)[of v]) (simp add: matrix_vector_linear im M)
        have "M = outer (M *v \<rho>) \<rho>"
        proof (rule matrix_eq[THEN iffD2], rule allI)
          fix v show "M *v v = outer (M *v \<rho>) \<rho> *v v" unfolding cinner_outer by (rule Mv)
        qed
        hence "M ** W ** adj N = outer (M *v \<rho>) (N *v (adj W *v \<rho>))"
          by (metis (no_types, lifting) adj_adj outer_adj)
        thus ?thesis using W M(1) N unfolding first_complement by (metis trace_outer)
      qed
      let ?w = "adj W *v \<rho>"
      have "cinner (N1 *v ?w) (N1 *v \<rho>) = 0" by (rule tr[OF N1(1,2,1)])
      moreover have "N1 *v ?w = cinner \<rho> ?w *s (N1 *v \<rho>)" by (subst \<rho>(4)[of ?w]) (simp add: matrix_vector_linear im N1)
      moreover have "cinner (N1 *v \<rho>) (N1 *v \<rho>) \<noteq> 0"
      proof
        assume "cinner (N1 *v \<rho>) (N1 *v \<rho>) = 0"
        hence "N1 *v \<rho> = 0" by (simp add: cinner_self_norm)
        thus False using N1(3) by simp
      qed
      ultimately have wr: "cinner \<rho> ?w = 0" by (simp add: cinner_scale_left)
      hence "?w = cinner a ?w *s a + cinner b ?w *s b" using \<rho>(4)[of ?w] by simp
      hence M0w: "M0 *v ?w = cinner a ?w *s \<alpha> + cinner b ?w *s \<beta>" using im[OF M0(1)] M0(2) by (metis matrix_vector_linear(4,5) vec.scale_one)
      have "cnj (cinner a ?w) = 0" using tr[OF N1(1,2) M0(1)] unfolding M0w by (simp add: cinner_plus cinner_scale_left N1)
      moreover have "cnj (cinner b ?w) = 0" using tr[OF N2(1,2) M0(1)] unfolding M0w by (simp add: cinner_plus cinner_scale_left N2)
      ultimately show ?thesis using \<rho>(4)[of ?w] wr by simp
    qed
    have both: "W *v \<rho> = 0 \<and> adj W *v \<rho> = 0" if W: "W \<in> complement A 1" for W
      using half[OF W] half[OF perp_power_system_adj[OF W]] by simp
    have on_plane: "M ** W ** adj N = mscale (l M * cnj (l N)) (M0 ** W ** adj M0)" if W: "W \<in> complement A 1" and MN: "M \<in> ?K" "N \<in> ?K" for W M N
    proof -
      have MM: "M *v v = l M *s (M0 *v v)" if v: "cinner \<rho> v = 0" and M: "M \<in> ?K" for M v
        by (subst (1 2) \<rho>(4)[of v]) (simp add: v matrix_vector_linear im[OF M] im[OF M0(1)] M0(2) vec.scale_right_distrib mult.commute)
      have rW: "cinner \<rho> (W *v v) = 0" "cinner \<rho> (adj W *v v) = 0" for v
        using both[OF W] cinner_adj_left[of W \<rho> v] cinner_adj_left[of "adj W" \<rho> v] by simp_all
      have 1: "M ** W = mscale (l M) (M0 ** W)" by (rule matrix_eq[THEN iffD2]) (simp add: matrix_vector_mul_assoc[symmetric] MM[OF rW(1) MN(1)] matrix_vector_linear)
      have "N ** adj W = mscale (l N) (M0 ** adj W)" by (rule matrix_eq[THEN iffD2]) (simp add: matrix_vector_mul_assoc[symmetric] MM[OF rW(2) MN(2)] matrix_vector_linear)
      from arg_cong[OF this, of adj] have 2: "W ** adj N = mscale (cnj (l N)) (W ** adj M0)" by (simp add: adj_mult mult_mscale)
      have "M ** W ** adj N = mscale (l M) (M0 ** (W ** adj N))" unfolding 1 mult_mscale by (simp only: matrix_mul_assoc)
      also have "\<dots> = mscale (l M * cnj (l N)) (M0 ** W ** adj M0)" unfolding 2 mult_mscale by (simp add: matrix_mul_assoc vec_eq_iff mult_ac)
      finally show ?thesis .
    qed
    have charac: "W \<in> complement A 1 \<longleftrightarrow> W *v \<rho> = 0 \<and> adj W *v \<rho> = 0 \<and> trace W = 0" for W
    proof
      assume h: "W *v \<rho> = 0 \<and> adj W *v \<rho> = 0 \<and> trace W = 0"
      hence h1: "W *v \<rho> = 0" "adj W *v \<rho> = 0" "trace W = 0" by simp_all
      have rW: "cinner \<rho> (W *v v) = 0" for v using h1(2) cinner_adj_left[of W \<rho> v] by simp
      let ?w = "\<lambda>p q. cinner p (W *v q)"
      have Wa: "W *v a = ?w a a *s a + ?w b a *s b" "W *v b = ?w a b *s a + ?w b b *s b" using \<rho>(4)[of "W *v a"] \<rho>(4)[of "W *v b"] rW by simp_all
      have W: "W = outer (W *v a) a + outer (W *v b) b"
      proof (rule matrix_eq[THEN iffD2], rule allI)
        fix v show "W *v v = (outer (W *v a) a + outer (W *v b) b) *v v" by (subst \<rho>(4)[of v]) (simp add: matrix_vector_linear h1(1) cinner_outer)
      qed
      have t0: "trace (outer (W *v a) a + outer (W *v b) b) = ?w a a + ?w b b" by (simp add: hs_one[symmetric] hs_plus, simp add: hs_one trace_outer)
      have t: "?w a a + ?w b b = 0" using h1(3) W t0 by simp
      show "W \<in> complement A 1" unfolding first_complement
      proof (intro ballI)
        fix M N assume MN: "M \<in> ?K" "N \<in> ?K"
        have "M ** W ** adj N = outer (M *v (W *v a)) (N *v a) + outer (M *v (W *v b)) (N *v b)"
          by (subst W) (simp add: mult_add sandwich_outer)
        hence "trace (M ** W ** adj N) = cinner (N *v a) (M *v (W *v a)) + cinner (N *v b) (M *v (W *v b))"
          by (simp add: hs_one[symmetric] hs_plus, simp add: hs_one trace_outer)
        also have "\<dots> = cnj (l N) * l M * (?w a a + ?w b b) * cinner \<alpha> \<alpha>"
          by (subst Wa(1), subst Wa(2)) (simp add: matrix_vector_linear im MN cinner_plus cinner_scale_left cinner_scale_right oo oo' eq algebra_simps)
        finally show "trace (M ** W ** adj N) = 0" using t by simp
      qed
    qed (use both complement_traceless[OF ch] in blast)
    have sub: "complement A 2 \<subseteq> complement A 1" by (rule complement_decreasing[OF ch]) simp
    have two: "Suc 1 = 2" by simp
    show ?thesis
    proof (cases "cinner \<rho> \<alpha> = 0 \<and> cinner \<rho> \<beta> = 0")
      case True
      have "W \<in> complement A 2" if W: "W \<in> complement A 1" for W
      proof -
        have M0\<rho>: "adj M0 *v \<rho> = cinner \<rho> (adj M0 *v \<rho>) *s \<rho>"
        proof -
          have "cinner a (adj M0 *v \<rho>) = 0" "cinner b (adj M0 *v \<rho>) = 0"
            using cinner_adj_left[of M0 \<rho> a] cinner_adj_left[of M0 \<rho> b] True im[OF M0(1)] by (simp_all add: cinner_scale_right cinner_zero_flip)
          thus ?thesis using \<rho>(4)[of "adj M0 *v \<rho>"] by simp
        qed
        have "M0 ** W ** adj M0 \<in> complement A 1" unfolding charac
        proof (intro conjI)
          have "W *v (adj M0 *v \<rho>) = 0" "adj W *v (adj M0 *v \<rho>) = 0" using both[OF W] by (subst M0\<rho>, simp add: matrix_vector_linear)+
          thus "(M0 ** W ** adj M0) *v \<rho> = 0" "adj (M0 ** W ** adj M0) *v \<rho> = 0" by (simp_all add: adj_mult matrix_vector_mul_assoc[symmetric])
          show "trace (M0 ** W ** adj M0) = 0" using W M0(1) unfolding first_complement by blast
        qed
        hence "\<forall>i j. A i ** W ** adj (A j) \<in> complement A 1"
          unfolding on_plane[OF W kraus_in_space kraus_in_space] by (intro allI mspace.subspace_scale[OF subspace_perp])
        thus ?thesis using perp_power_system_Suc[of W A 1] unfolding two by blast
      qed
      thus ?thesis using sub by blast
    next
      case no: False
      have "W = 0" if W: "W \<in> complement A 2" for W
      proof -
        have W1: "W \<in> complement A 1" using W sub by blast
        have "M0 ** W ** adj M0 \<in> complement A 1" using kraus_space_image[of W A 1, OF _ M0(1) M0(1)] W unfolding two by blast
        hence z: "M0 *v (W *v (adj M0 *v \<rho>)) = 0" "M0 *v (adj W *v (adj M0 *v \<rho>)) = 0"
          using both[of "M0 ** W ** adj M0"] by (simp_all add: adj_mult matrix_vector_mul_assoc[symmetric])
        have inj: "v = 0" if v: "cinner \<rho> v = 0" "M0 *v v = 0" for v
        proof -
          have e: "v = cinner a v *s a + cinner b v *s b" using \<rho>(4)[of v] v(1) by simp
          have "0 = cinner a v *s \<alpha> + cinner b v *s \<beta>" using v(2) im[OF M0(1)] M0(2) by (subst (asm) e) (simp add: matrix_vector_linear)
          from arg_cong[OF this, of "cinner \<alpha>"] arg_cong[OF this, of "cinner \<beta>"] have "cinner a v = 0" "cinner b v = 0"
            using a0 eq by (simp_all add: cinner_plus cinner_scale_right oo oo')
          thus ?thesis using e by simp
        qed
        have rW: "cinner \<rho> (W *v v) = 0" "cinner \<rho> (adj W *v v) = 0" for v
          using both[OF W1] cinner_adj_left[of W \<rho> v] cinner_adj_left[of "adj W" \<rho> v] by simp_all
        let ?x = "adj M0 *v \<rho>"
        let ?q = "?x - cinner \<rho> ?x *s \<rho>"
        have z2: "W *v ?x = 0" "adj W *v ?x = 0" using inj rW z by blast+
        have qn: "?q \<noteq> 0"
        proof
          assume "?q = 0"
          hence e: "?x = cinner \<rho> ?x *s \<rho>" by simp
          have "cinner ?x a = 0" "cinner ?x b = 0" by (subst e, simp add: cinner_scale_left \<rho>')+
          thus False using no im[OF M0(1)] M0(2) unfolding cinner_adj_left by simp
        qed
        show ?thesis
        proof (rule traceless_in_plane[OF complement_traceless[OF ch W] \<rho>0 qn])
          show "cinner \<rho> ?q = 0" by (simp add: cinner_diff cinner_scale_right \<rho>(1))
        qed (use both[OF W1] z2 in \<open>simp_all add: matrix_vector_linear\<close>)
      qed
      moreover have "0 \<in> complement A 2" by (rule mspace.subspace_0[OF subspace_perp])
      ultimately show ?thesis by blast
    qed
  qed simp
qed

end
