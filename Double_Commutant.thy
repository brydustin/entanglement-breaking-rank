theory Double_Commutant
  imports Functions_Of_Matrices
begin

section \<open>The double commutant theorem for matrices\<close>

definition star_closed :: "(complex ^ 'd::finite ^ 'd) set \<Rightarrow> bool" where
  "star_closed S \<longleftrightarrow> (\<forall>X\<in>S. adj X \<in> S)"

definition commutant :: "(complex ^ 'd::finite ^ 'd) set \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "commutant S = {X. \<forall>Y\<in>S. X ** Y = Y ** X}"

definition generated_algebra :: "(complex ^ 'd::finite ^ 'd) set \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "generated_algebra S = \<Inter>{\<A>. matrix_algebra \<A> \<and> star_closed \<A> \<and> S \<subseteq> \<A>}"

lemma commutant_algebra: "matrix_algebra (commutant S)"
  unfolding matrix_algebra_def
proof (intro conjI ballI)
  show "mspace.subspace (commutant S)"
    by (rule mspace.subspaceI) (auto simp: commutant_def mult_add mult_mscale)
  show "mat 1 \<in> commutant S" by (simp add: commutant_def)
  fix X Y assume XY: "X \<in> commutant S" "Y \<in> commutant S"
  have "X ** Y ** Z = Z ** (X ** Y)" if "Z \<in> S" for Z
  proof -
    have "X ** Y ** Z = X ** (Y ** Z)" by (simp only: matrix_mul_assoc)
    also have "\<dots> = X ** Z ** Y" using XY(2) that by (simp add: commutant_def matrix_mul_assoc)
    also have "\<dots> = Z ** X ** Y" using XY(1) that by (simp add: commutant_def)
    finally show ?thesis by (simp only: matrix_mul_assoc)
  qed
  thus "X ** Y \<in> commutant S" by (simp add: commutant_def)
qed

lemma commutant_star: "star_closed S \<Longrightarrow> star_closed (commutant S)"
  unfolding star_closed_def
proof
  fix X assume S: "\<forall>X\<in>S. adj X \<in> S" and X: "X \<in> commutant S"
  have "adj X ** Y = Y ** adj X" if "Y \<in> S" for Y
  proof -
    have "X ** adj Y = adj Y ** X" using S X that by (simp add: commutant_def)
    from arg_cong[OF this, of adj] show ?thesis by (simp add: adj_mult)
  qed
  thus "adj X \<in> commutant S" by (simp add: commutant_def)
qed

lemma commutant_antimono: "S \<subseteq> T \<Longrightarrow> commutant T \<subseteq> commutant S"
  by (auto simp: commutant_def)

lemma subset_double_commutant: "S \<subseteq> commutant (commutant S)"
  by (auto simp: commutant_def)

text \<open>The orthogonal projection $Q$ of $M_d$ onto $\mathcal A$ commutes with left multiplication by elements of $\mathcal A$.
So its matrices $(i,j)\mapsto Q_{ik,jl}$ lie in the commutant.\<close>

lemma hs_mult_left: "hs (X ** Y) Z = hs Y (adj X ** Z)" for X Y Z :: "complex ^ 'd::finite ^ 'd"
proof -
  have "hs (X ** Y) Z = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. cnj (X $ i $ k) * cnj (Y $ k $ j) * Z $ i $ j)"
    by (simp add: hs_def matrix_matrix_mult_def sum_distrib_right)
  also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>j\<in>UNIV. cnj (X $ i $ k) * cnj (Y $ k $ j) * Z $ i $ j)"
    by (rule sum.cong[OF refl], rule sum.swap)
  also have "\<dots> = (\<Sum>k\<in>UNIV. \<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cnj (X $ i $ k) * cnj (Y $ k $ j) * Z $ i $ j)" by (rule sum.swap)
  also have "\<dots> = (\<Sum>k\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>i\<in>UNIV. cnj (X $ i $ k) * cnj (Y $ k $ j) * Z $ i $ j)"
    by (rule sum.cong[OF refl], rule sum.swap)
  finally show ?thesis by (simp add: hs_def matrix_matrix_mult_def adj_def sum_distrib_left mult_ac)
qed

lemma mult_unit_matrix: "(M ** unit_matrix (a, b)) $ i $ j = (if j = b then M $ i $ a else 0)" for M :: "complex ^ 'd::finite ^ 'd"
proof -
  have "(M ** unit_matrix (a, b)) $ i $ j = (\<Sum>k\<in>UNIV. if k = a then (if j = b then M $ i $ a else 0) else 0)"
    unfolding matrix_matrix_mult_def vec_lambda_beta by (rule sum.cong) (auto simp: unit_matrix_def)
  thus ?thesis by simp
qed

theorem double_commutant:
  fixes \<A> :: "(complex ^ 'd::finite ^ 'd) set"
  assumes A: "matrix_algebra \<A>" and star: "star_closed \<A>"
  shows "commutant (commutant \<A>) = \<A>"
proof
  show "\<A> \<subseteq> commutant (commutant \<A>)" by (rule subset_double_commutant)
  have S: "mspace.subspace \<A>" and one: "mat 1 \<in> \<A>" and m: "\<And>X Y. X \<in> \<A> \<Longrightarrow> Y \<in> \<A> \<Longrightarrow> X ** Y \<in> \<A>" using A by (auto simp: matrix_algebra_def)
  note P = subspace_perp[of \<A>]
  have "\<exists>Q. \<forall>C. Q C \<in> \<A> \<and> C - Q C \<in> perp \<A>"
  proof (rule choice, rule allI)
    fix C obtain X Y where "X \<in> \<A>" "Y \<in> perp \<A>" "C = X + Y" using perp_decomposition[OF S, of C] by blast
    thus "\<exists>X. X \<in> \<A> \<and> C - X \<in> perp \<A>" by (intro exI[of _ X]) simp
  qed
  then obtain Q where Q: "\<And>C. Q C \<in> \<A>" "\<And>C. C - Q C \<in> perp \<A>" by blast
  have uniq: "Q C = X" if "X \<in> \<A>" "C - X \<in> perp \<A>" for C X
  proof -
    have "Q C - X \<in> \<A>" using Q(1) that(1) by (rule mspace.subspace_diff[OF S])
    moreover have "Q C - X = (C - X) - (C - Q C)" by simp
    hence "Q C - X \<in> perp \<A>" using mspace.subspace_diff[OF P that(2) Q(2)[of C]] by simp
    ultimately have "hs (Q C - X) (Q C - X) = 0" by (simp add: perp_def)
    thus ?thesis by (simp add: hs_self_zero)
  qed
  have add: "Q (C + D) = Q C + Q D" for C D
  proof (rule uniq)
    show "Q C + Q D \<in> \<A>" using Q(1) by (simp add: mspace.subspace_add[OF S])
    have e: "C + D - (Q C + Q D) = (C - Q C) + (D - Q D)" by simp
    show "C + D - (Q C + Q D) \<in> perp \<A>" unfolding e by (rule mspace.subspace_add[OF P Q(2) Q(2)])
  qed
  have sc: "Q (mscale c C) = mscale c (Q C)" for c C
  proof (rule uniq)
    show "mscale c (Q C) \<in> \<A>" using Q(1) by (simp add: mspace.subspace_scale[OF S])
    have "mscale c C - mscale c (Q C) = mscale c (C - Q C)" by (simp add: vec_eq_iff algebra_simps)
    thus "mscale c C - mscale c (Q C) \<in> perp \<A>" using mspace.subspace_scale[OF P Q(2)] by simp
  qed
  have left: "Q (X ** C) = X ** Q C" if X: "X \<in> \<A>" for X C
  proof (rule uniq)
    show "X ** Q C \<in> \<A>" using m[OF X Q(1)] .
    have "hs Y (X ** (C - Q C)) = 0" if "Y \<in> \<A>" for Y
    proof -
      have "adj X ** Y \<in> \<A>" using m star X that by (simp add: star_closed_def)
      hence "hs (adj X ** Y) (C - Q C) = 0" using Q(2)[of C] by (simp add: perp_def)
      thus ?thesis unfolding hs_mult_left by simp
    qed
    hence "X ** (C - Q C) \<in> perp \<A>" by (simp add: perp_def)
    thus "X ** C - X ** Q C \<in> perp \<A>" by (simp add: mult_diff)
  qed
  have sum: "Q (\<Sum>i\<in>I. F i) = (\<Sum>i\<in>I. Q (F i))" for I and F :: "'i \<Rightarrow> complex ^ 'd ^ 'd"
  proof -
    have "Q 0 = 0" using sc[of 0 0] by (simp add: vec_eq_iff)
    thus ?thesis by (induction I rule: infinite_finite_induct) (simp_all add: add)
  qed
  define R where "R k l = ((\<chi> i j. Q (unit_matrix (j, l)) $ i $ k) :: complex ^ 'd ^ 'd)" for k l
  have expand: "Q C $ i $ k = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. R k l $ i $ j * C $ j $ l)" for C i k
  proof -
    have C: "C = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. mscale (C $ j $ l) (unit_matrix (j, l)))"
    proof -
      have "(\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. mscale (C $ j $ l) (unit_matrix (j, l))) $ a $ b = C $ a $ b" for a b
      proof -
        have "(\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. mscale (C $ j $ l) (unit_matrix (j, l))) $ a $ b = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. if j = a then (if l = b then C $ a $ b else 0) else 0)"
          unfolding sum_matrix_entry by (intro sum.cong refl) (auto simp: unit_matrix_def)
        thus ?thesis by simp
      qed
      thus ?thesis by (simp add: vec_eq_iff)
    qed
    show ?thesis by (subst C) (simp add: sum sc R_def mult.commute)
  qed
  have RC: "R k l \<in> commutant \<A>" for k l
    unfolding commutant_def
  proof (intro CollectI ballI)
    fix X assume X: "X \<in> \<A>"
    have "(X ** R k l) $ i $ j = (R k l ** X) $ i $ j" for i j
    proof -
      have "(X ** R k l) $ i $ j = (X ** Q (unit_matrix (j, l))) $ i $ k" by (simp add: matrix_matrix_mult_def R_def)
      also have "\<dots> = Q (X ** unit_matrix (j, l)) $ i $ k" unfolding left[OF X] ..
      also have "\<dots> = (\<Sum>b\<in>UNIV. \<Sum>a\<in>UNIV. if b = l then R k l $ i $ a * X $ a $ j else 0)"
        unfolding expand mult_unit_matrix by (intro sum.cong refl) auto
      also have "\<dots> = (\<Sum>b\<in>UNIV. if b = l then (\<Sum>a\<in>UNIV. R k l $ i $ a * X $ a $ j) else 0)" by (intro sum.cong refl) simp
      also have "\<dots> = (R k l ** X) $ i $ j" by (simp add: matrix_matrix_mult_def)
      finally show ?thesis .
    qed
    thus "R k l ** X = X ** R k l" by (simp add: vec_eq_iff)
  qed
  show "commutant (commutant \<A>) \<subseteq> \<A>"
  proof
    fix T assume T: "T \<in> commutant (commutant \<A>)"
    have c: "T ** R k l = R k l ** T" for k l using T RC by (simp add: commutant_def)
    have "Q (T ** C) $ i $ k = (T ** Q C) $ i $ k" for C i k
    proof -
      have "Q (T ** C) $ i $ k = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>a\<in>UNIV. R k l $ i $ j * T $ j $ a * C $ a $ l)"
        unfolding expand by (simp add: matrix_matrix_mult_def sum_distrib_left mult.assoc)
      also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>a\<in>UNIV. \<Sum>j\<in>UNIV. R k l $ i $ j * T $ j $ a * C $ a $ l)" by (rule sum.cong[OF refl], rule sum.swap)
      also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>a\<in>UNIV. (R k l ** T) $ i $ a * C $ a $ l)" by (simp add: matrix_matrix_mult_def sum_distrib_right)
      also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>a\<in>UNIV. \<Sum>j\<in>UNIV. T $ i $ j * (R k l $ j $ a * C $ a $ l))" unfolding c[symmetric] by (simp add: matrix_matrix_mult_def sum_distrib_right mult.assoc)
      also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>a\<in>UNIV. T $ i $ j * (R k l $ j $ a * C $ a $ l))" by (rule sum.cong[OF refl], rule sum.swap)
      also have "\<dots> = (\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. \<Sum>a\<in>UNIV. T $ i $ j * (R k l $ j $ a * C $ a $ l))" by (rule sum.swap)
      also have "\<dots> = (T ** Q C) $ i $ k" by (simp add: matrix_matrix_mult_def expand sum_distrib_left)
      finally show ?thesis .
    qed
    hence "Q (T ** C) = T ** Q C" for C by (simp add: vec_eq_iff)
    from this[of "mat 1"] have "Q (T ** mat 1) = T ** Q (mat 1)" .
    moreover have "Q (mat 1) = mat 1" using one mspace.subspace_0[OF P] by (intro uniq) simp_all
    ultimately have "Q T = T" by simp
    thus "T \<in> \<A>" using Q(1)[of T] by simp
  qed
qed

corollary generated_algebra_eq:
  assumes "star_closed S"
  shows "generated_algebra S = commutant (commutant S)"
proof
  show "generated_algebra S \<subseteq> commutant (commutant S)"
    unfolding generated_algebra_def using commutant_algebra commutant_star[OF commutant_star[OF assms]] subset_double_commutant by blast
  show "commutant (commutant S) \<subseteq> generated_algebra S"
    unfolding generated_algebra_def
  proof (intro Inter_greatest)
    fix \<A> assume "\<A> \<in> {\<A>. matrix_algebra \<A> \<and> star_closed \<A> \<and> S \<subseteq> \<A>}"
    hence A: "matrix_algebra \<A>" "star_closed \<A>" "S \<subseteq> \<A>" by auto
    have "commutant (commutant S) \<subseteq> commutant (commutant \<A>)" by (intro commutant_antimono A(3))
    thus "commutant (commutant S) \<subseteq> \<A>" unfolding double_commutant[OF A(1,2)] .
  qed
qed

end
