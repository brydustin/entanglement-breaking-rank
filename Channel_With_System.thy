theory Channel_With_System
  imports All_Channels
begin

section \<open>Channels with a given operator system and Choi rank\<close>

text \<open>An operator system is a subspace of $M_d$ that is closed under adjoints and contains $I$.\<close>

lemma hermitian_generators:
  fixes S :: "(complex ^ 'd::finite ^ 'd) set" and z :: "'k::finite"
  assumes S: "mspace.subspace S" and ad: "\<And>X. X \<in> S \<Longrightarrow> adj X \<in> S" and one: "mat 1 \<in> S"
    and dim: "mspace.dim S \<le> CARD('k) * CARD('k)"
  shows "\<exists>X :: 'k \<times> 'k \<Rightarrow> complex ^ 'd ^ 'd. (\<forall>p. adj (X p) = X p) \<and> X (z, z) = mat 1 \<and> mspace.span (range X) = S"
proof -
  define H where "H = {X \<in> S. adj X = X}"
  have i1: "mspace.independent {mat 1 :: complex ^ 'd ^ 'd}"
  proof -
    have "(mat 1 :: complex ^ 'd ^ 'd) $ x $ x \<noteq> 0" for x by (simp add: mat_def)
    hence "(mat 1 :: complex ^ 'd ^ 'd) \<noteq> 0" by (metis zero_index)
    thus ?thesis by simp
  qed
  have "{mat 1} \<subseteq> H" using one by (simp add: H_def)
  then obtain B where B: "{mat 1} \<subseteq> B" "B \<subseteq> H" "mspace.independent B" "H \<subseteq> mspace.span B"
    using mspace.maximal_independent_subset_extend[OF _ i1] by blast
  have sB: "mspace.span B = S"
  proof
    show "mspace.span B \<subseteq> S" using B(2) S by (intro mspace.span_minimal) (auto simp: H_def)
    show "S \<subseteq> mspace.span B"
    proof
      fix X assume X: "X \<in> S"
      note aX = ad[OF X]
      let ?H = "X + adj X" and ?K = "mscale \<i> X + mscale (- \<i>) (adj X)"
      have "adj ?H = ?H" "adj ?K = ?K" unfolding adj_add mult_mscale adj_adj by (simp_all add: vec_eq_iff)
      moreover have "?H \<in> S" by (rule mspace.subspace_add[OF S X aX])
      moreover have "?K \<in> S" by (rule mspace.subspace_add[OF S mspace.subspace_scale[OF S X] mspace.subspace_scale[OF S aX]])
      ultimately have "?H \<in> mspace.span B" "?K \<in> mspace.span B" using B(4) by (auto simp: H_def)
      moreover have "X = mscale (1 / 2) ?H + mscale (- \<i> / 2) ?K" by (simp add: vec_eq_iff algebra_simps)
      ultimately show "X \<in> mspace.span B" by (metis mspace.span_add mspace.span_scale)
    qed
  qed
  have fB: "finite B" using B(3) by (rule mspace.finiteI_independent)
  have "card B = mspace.dim S" using mspace.dim_eq_card_independent[OF B(3)] mspace.dim_span[of B] sB by simp
  hence "card (B - {mat 1}) \<le> card (UNIV - {(z, z)} :: ('k \<times> 'k) set)" using dim B(1) fB by (simp add: card_Diff_subset)
  then obtain h where h: "inj_on h (B - {mat 1})" "h ` (B - {mat 1}) \<subseteq> UNIV - {(z, z)}"
    using card_le_inj[of "B - {mat 1}" "UNIV - {(z, z)} :: ('k \<times> 'k) set"] fB by auto
  define X where "X p = (if p \<in> h ` (B - {mat 1}) then inv_into (B - {mat 1}) h p else mat 1)" for p
  have XB: "X p \<in> B" for p using B(1) inv_into_into[of p h "B - {mat 1}"] by (auto simp: X_def)
  have zz: "X (z, z) = mat 1" using h(2) by (auto simp: X_def)
  have "B \<subseteq> range X"
  proof
    fix Y assume Y: "Y \<in> B"
    show "Y \<in> range X"
    proof (cases "Y = mat 1")
      case True thus ?thesis using zz by (metis rangeI)
    next
      case False
      hence "X (h Y) = Y" using Y h(1) by (simp add: X_def inv_into_f_f)
      thus ?thesis by (metis rangeI)
    qed
  qed
  hence "range X = B" using XB by blast
  moreover have "adj (X p) = X p" for p using XB[of p] B(2) unfolding H_def by blast
  ultimately show ?thesis using sB zz by blast
qed

lemma form_bound: "\<exists>K>0. \<forall>v. \<bar>Re (cinner v (M *v v))\<bar> \<le> K * (norm v)\<^sup>2" for M :: "complex ^ 'd::finite ^ 'd"
proof -
  obtain K where K: "K > 0" "\<And>v. norm (M *v v) \<le> norm v * K" using bounded_linear.pos_bounded[OF matrix_vector_mul_bounded_linear[of M]] by blast
  have "\<bar>Re (cinner v (M *v v))\<bar> \<le> K * (norm v)\<^sup>2" for v
  proof -
    have "\<bar>v \<bullet> (M *v v)\<bar> \<le> norm v * norm (M *v v)" by (rule Cauchy_Schwarz_ineq2)
    also have "\<dots> \<le> norm v * (norm v * K)" by (rule mult_left_mono[OF K(2)]) simp
    finally show ?thesis unfolding inner_Re_cinner by (simp add: power2_eq_square mult_ac)
  qed
  thus ?thesis using K(1) by blast
qed

theorem channel_with_system:
  fixes S :: "(complex ^ 'd::finite ^ 'd) set"
  assumes S: "mspace.subspace S" and ad: "\<And>X. X \<in> S \<Longrightarrow> adj X \<in> S" and one: "mat 1 \<in> S"
    and dim: "mspace.dim S \<le> CARD('k::finite) * CARD('k)"
  shows "\<exists>A :: 'k \<Rightarrow> complex ^ 'd ^ ('k \<times> 'd). channel A \<and> operator_system A = S \<and>
    (\<forall>c. (\<Sum>i\<in>UNIV. mscale (c i) (A i)) = 0 \<longrightarrow> (\<forall>i. c i = 0))"
proof -
  obtain z :: 'k where True by blast
  obtain X :: "'k \<times> 'k \<Rightarrow> complex ^ 'd ^ 'd" where X: "\<And>p. adj (X p) = X p" and Xz: "X (z, z) = mat 1" and sX: "mspace.span (range X) = S"
    using hermitian_generators[OF S ad one dim] by blast
  have XS: "X p \<in> S" for p using sX mspace.span_base[of "X p" "range X"] by blast
  note add = mspace.subspace_add[OF S] and sc = mspace.subspace_scale[OF S]
  define D where "D = (\<Sum>l\<in>UNIV - {z}. X (l, l))"
  define G where "G i j = (if i = j then (if i = z then mscale (- 1) D else X (i, i)) else (X (i, j) + X (j, i)) + mscale \<i> (X (i, j) + mscale (- 1) (X (j, i))))" for i j
  have DS: "D \<in> S" unfolding D_def by (intro mspace.subspace_sum[OF S] XS)
  have GS: "G i j \<in> S" for i j unfolding G_def by (cases "i = j"; cases "i = z") (simp_all only: if_True if_False simp_thms add sc XS DS)
  have aD: "adj D = D"
  proof -
    have "adj (\<Sum>l\<in>I. X (l, l)) = (\<Sum>l\<in>I. X (l, l))" for I
      by (induction I rule: infinite_finite_induct) (simp_all add: adj_add X, simp_all add: adj_def vec_eq_iff)
    thus ?thesis by (simp add: D_def)
  qed
  have aG: "adj (G i j) = G j i" for i j
    unfolding G_def
    by (cases "i = j"; cases "i = z") (simp_all only: if_True if_False simp_thms eq_commute[of j i] adj_add mult_mscale X aD, simp_all add: vec_eq_iff algebra_simps)
  have tG: "(\<Sum>i\<in>UNIV. G i i) = 0"
  proof -
    have "(\<Sum>i\<in>UNIV. G i i) = G z z + (\<Sum>i\<in>UNIV - {z}. G i i)" by (rule sum.remove) simp_all
    also have "(\<Sum>i\<in>UNIV - {z}. G i i) = D" unfolding D_def by (rule sum.cong) (simp_all add: G_def)
    finally show ?thesis by (simp add: G_def vec_eq_iff)
  qed
  define n where "n = real CARD('k)"
  have n: "n > 0" by (simp add: n_def)
  obtain K where K: "K > 0" "\<And>v. \<bar>Re (cinner v (block_matrix G *v v))\<bar> \<le> K * (norm v)\<^sup>2" using form_bound by blast
  define \<epsilon> where "\<epsilon> = 1 / (2 * n * K)"
  have e0: "\<epsilon> > 0" using n K(1) by (simp add: \<epsilon>_def)
  have eK: "1 / n - \<epsilon> * K = 1 / (2 * n)" using n K(1) by (simp add: \<epsilon>_def field_simps)
  define P where "P i j = (if i = j then mscale (of_real (1 / n)) (mat 1) else 0) + mscale (of_real \<epsilon>) (G i j)" for i j
  have PS: "P i j \<in> S" for i j
    unfolding P_def using GS one mspace.subspace_0[OF S] by (cases "i = j") (simp_all only: if_True if_False add sc simp_thms)
  have sumP: "(\<Sum>i\<in>UNIV. P i i) = mat 1"
  proof -
    have "(\<Sum>i\<in>UNIV. P i i) = (\<Sum>i\<in>(UNIV :: 'k set). mscale (of_real (1 / n)) (mat 1)) + mscale (of_real \<epsilon>) (\<Sum>i\<in>UNIV. G i i)"
      by (simp add: P_def sum.distrib vec_eq_iff sum_distrib_left)
    moreover have "(\<Sum>i\<in>(UNIV :: 'k set). mscale (of_real (1 / n)) (mat 1)) = (mat 1 :: complex ^ 'd ^ 'd)"
      unfolding vec_eq_iff sum_matrix_entry by (simp add: n_def)
    ultimately show ?thesis unfolding tG by (simp add: vec_eq_iff)
  qed
  have low: "Re (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (v i) (P i j *v v j)) \<ge> 1 / (2 * n) * (\<Sum>i\<in>UNIV. (norm (v i))\<^sup>2)" for v
  proof -
    define w :: "complex ^ ('k \<times> 'd)" where "w = (\<chi> p. v (fst p) $ snd p)"
    have vw: "(\<chi> x. w $ (i, x)) = v i" for i by (simp add: w_def vec_eq_iff)
    have "block_matrix P = mscale (of_real (1 / n)) (mat 1) + mscale (of_real \<epsilon>) (block_matrix G)"
      by (auto simp: block_matrix_def P_def vec_eq_iff mat_def)
    hence "cinner w (block_matrix P *v w) = of_real (1 / n) * cinner w w + of_real \<epsilon> * cinner w (block_matrix G *v w)"
      by (simp only: matrix_vector_mult_add_rdistrib mscale_vector cinner_plus cinner_scale_right matrix_vector_mul_lid)
    hence "Re (cinner w (block_matrix P *v w)) = 1 / n * (norm w)\<^sup>2 + \<epsilon> * Re (cinner w (block_matrix G *v w))" by (simp add: cinner_self_norm)
    moreover have "\<epsilon> * Re (cinner w (block_matrix G *v w)) \<ge> \<epsilon> * (- (K * (norm w)\<^sup>2))"
      using K(2)[of w] e0 by (intro mult_left_mono) simp_all
    ultimately have "Re (cinner w (block_matrix P *v w)) \<ge> (1 / n - \<epsilon> * K) * (norm w)\<^sup>2" by (simp add: algebra_simps)
    moreover have "(norm w)\<^sup>2 = (\<Sum>i\<in>UNIV. (norm (v i))\<^sup>2)"
    proof -
      have "complex_of_real ((norm w)\<^sup>2) = (\<Sum>i\<in>UNIV. cinner (v i) (v i))"
        unfolding cinner_self_norm[symmetric] cinner_def sum_over_pairs by (simp add: w_def)
      thus ?thesis unfolding cinner_self_norm of_real_sum[symmetric] of_real_eq_iff .
    qed
    ultimately show ?thesis unfolding block_form vw eK by simp
  qed
  have "positive_blocks P"
    unfolding positive_blocks_def
  proof (intro conjI allI)
    show "adj (P i j) = P j i" for i j unfolding P_def by (simp add: adj_add mult_mscale aG) (simp add: adj_def vec_eq_iff)
    fix v :: "'k \<Rightarrow> complex ^ 'd"
    have "0 \<le> 1 / (2 * n) * (\<Sum>i\<in>UNIV. (norm (v i))\<^sup>2)" using n by (simp add: sum_nonneg)
    thus "0 \<le> Re (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (v i) (P i j *v v j))" using low[of v] by linarith
  qed
  from channel_of_blocks[OF this sumP] obtain A :: "'k \<Rightarrow> complex ^ 'd ^ ('k \<times> 'd)"
    where A: "channel A" "\<And>i j. adj (A i) ** A j = P i j" "operator_system A = mspace.span {P i j |i j. True}" by blast
  have "mspace.span {P i j |i j. True} = S"
  proof
    let ?U = "mspace.span {P i j |i j. True}"
    show "?U \<subseteq> S" using PS S by (intro mspace.span_minimal) auto
    have PU: "P i j \<in> ?U" for i j by (rule mspace.span_base) blast
    have oU: "mat 1 \<in> ?U" unfolding sumP[symmetric] by (intro mspace.span_sum PU)
    have GU: "G i j \<in> ?U" for i j
    proof -
      have g: "G i j = mscale (of_real (1 / \<epsilon>)) (P i j + mscale (if i = j then - of_real (1 / n) else 0) (mat 1))"
        using e0 by (simp add: P_def vec_eq_iff field_simps)
      show ?thesis unfolding g by (intro mspace.span_add mspace.span_scale PU oU)
    qed
    have "X p \<in> ?U" for p
    proof -
      obtain i j where p: "p = (i, j)" by fastforce
      show ?thesis
      proof (cases "i = j")
        case True
        show ?thesis
        proof (cases "i = z")
          case T: True thus ?thesis using oU Xz p \<open>i = j\<close> by simp
        next
          case False thus ?thesis using GU[of i i] p True by (simp add: G_def)
        qed
      next
        case False
        have "X p = mscale (1 / 4) (G i j + G j i) + mscale (- \<i> / 4) (G i j + mscale (- 1) (G j i))"
          using False by (simp add: p G_def vec_eq_iff algebra_simps)
        thus ?thesis using GU by (metis mspace.span_add mspace.span_scale)
      qed
    qed
    hence "mspace.span (range X) \<subseteq> ?U" by (intro mspace.span_minimal) auto
    thus "S \<subseteq> ?U" unfolding sX .
  qed
  moreover have "c i = 0" if c: "(\<Sum>i\<in>UNIV. mscale (c i) (A i)) = 0" for c i
  proof -
    obtain x :: 'd where True by blast
    let ?e = "axis x 1 :: complex ^ 'd"
    have "(\<Sum>i\<in>UNIV. A i *v (c i *s ?e)) = (\<Sum>i\<in>UNIV. mscale (c i) (A i)) *v ?e"
    proof -
      have sv: "mscale a M *v u = a *s (M *v u)" for a u and M :: "complex ^ 'd ^ ('k \<times> 'd)"
        by (simp add: matrix_vector_mult_def vec_eq_iff sum_distrib_left mult_ac)
      have "(\<Sum>i\<in>I. A i *v (c i *s ?e)) = (\<Sum>i\<in>I. mscale (c i) (A i)) *v ?e" for I
        by (induction I rule: infinite_finite_induct)
          (simp_all add: matrix_vector_mult_add_rdistrib sv matrix_vector_scale)
      thus ?thesis .
    qed
    hence "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (c i *s ?e) (P i j *v (c j *s ?e))) = 0"
      using block_form_of_products[of "\<lambda>i. c i *s ?e" A] unfolding A(2) c by simp
    hence "1 / (2 * n) * (\<Sum>i\<in>UNIV. (norm (c i *s ?e))\<^sup>2) \<le> 0" using low[of "\<lambda>i. c i *s ?e"] by simp
    hence "(\<Sum>i\<in>UNIV. (norm (c i *s ?e))\<^sup>2) \<le> 0" using n by (simp add: field_simps)
    hence "(\<Sum>i\<in>UNIV. (norm (c i *s ?e))\<^sup>2) = 0" by (intro antisym sum_nonneg) simp_all
    hence "(norm (c i *s ?e))\<^sup>2 = 0" by (subst (asm) sum_nonneg_eq_0_iff) simp_all
    hence "c i *s ?e = 0" by simp
    hence "(c i *s ?e) $ x = 0" by simp
    thus ?thesis by (simp add: axis_def)
  qed
  ultimately show ?thesis using A(1,3) by blast
qed

lemma dim_operator_system_le: "mspace.dim (operator_system A) \<le> CARD('k) * CARD('k)" for A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite"
proof -
  have "mspace.dim (operator_system A) \<le> card (range (products A))" unfolding operator_system_def by (rule mspace.dim_le_card) simp_all
  also have "\<dots> \<le> card (UNIV :: ('k \<times> 'k) set)" by (rule card_image_le) simp
  finally show ?thesis by simp
qed

end
