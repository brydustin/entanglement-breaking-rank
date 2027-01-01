theory Complex_Matrix_Spaces
  imports Hermitian_Expansion
begin

section \<open>Complex subspaces of matrices\<close>

definition mscale :: "complex \<Rightarrow> complex ^ 'n ^ 'm \<Rightarrow> complex ^ 'n ^ 'm" where
  "mscale c A = (\<chi> i j. c * A $ i $ j)"

lemma mscale_entry [simp]: "mscale c A $ i $ j = c * A $ i $ j"
  by (simp add: mscale_def)

definition unit_matrix :: "'m \<times> 'n \<Rightarrow> complex ^ 'n ^ 'm" where
  "unit_matrix p = (\<chi> i j. if (i, j) = p then 1 else 0)"

lemma unit_matrix_entry [simp]: "unit_matrix p $ i $ j = (if (i, j) = p then 1 else 0)"
  by (simp add: unit_matrix_def)

lemma unit_matrix_inj: "inj unit_matrix"
proof (rule injI)
  fix p q :: "'a \<times> 'b" assume "unit_matrix p = (unit_matrix q :: complex ^ 'b ^ 'a)"
  hence "unit_matrix p $ fst p $ snd p = (unit_matrix q :: complex ^ 'b ^ 'a) $ fst p $ snd p" by simp
  thus "p = q" by (simp split: if_splits)
qed

interpretation mspace: vector_space mscale
  by unfold_locales (simp_all add: vec_eq_iff algebra_simps)

lemma sum_matrix_entry: "(\<Sum>x\<in>A. f x) $ i $ j = (\<Sum>x\<in>A. f x $ i $ j)"
  by simp

interpretation mspace: finite_dimensional_vector_space mscale "range unit_matrix :: (complex ^ 'n::finite ^ 'm::finite) set"
proof unfold_locales
  show "finite (range unit_matrix :: (complex ^ 'n ^ 'm) set)" by simp
  show "mspace.independent (range unit_matrix :: (complex ^ 'n ^ 'm) set)"
  proof (rule mspace.independent_if_scalars_zero)
    show "finite (range unit_matrix :: (complex ^ 'n ^ 'm) set)" by simp
    fix f :: "complex ^ 'n ^ 'm \<Rightarrow> complex" and x :: "complex ^ 'n ^ 'm" assume s: "(\<Sum>x\<in>range unit_matrix. mscale (f x) x) = 0" and "x \<in> range unit_matrix"
    then obtain p where p: "x = unit_matrix p" by blast
    have "0 = (\<Sum>q\<in>UNIV. mscale (f (unit_matrix q)) (unit_matrix q :: complex ^ 'n ^ 'm)) $ fst p $ snd p"
      using s unfolding sum.reindex[OF unit_matrix_inj] o_def by simp
    also have "\<dots> = (\<Sum>q\<in>UNIV. if q = p then f (unit_matrix q) else 0)" unfolding sum_matrix_entry by (intro sum.cong refl) auto
    finally show "f x = 0" by (simp add: p)
  qed
  show "mspace.span (range unit_matrix) = (UNIV :: (complex ^ 'n ^ 'm) set)"
  proof -
    have "A \<in> mspace.span (range unit_matrix)" for A :: "complex ^ 'n ^ 'm"
    proof -
      have "A $ i $ j = (\<Sum>p\<in>UNIV. mscale (A $ fst p $ snd p) (unit_matrix p)) $ i $ j" for i j
      proof -
        have "(\<Sum>p\<in>UNIV. mscale (A $ fst p $ snd p) (unit_matrix p)) $ i $ j = (\<Sum>p\<in>UNIV. if p = (i, j) then A $ fst p $ snd p else 0)"
          unfolding sum_matrix_entry by (intro sum.cong refl) auto
        thus ?thesis by simp
      qed
      hence "A = (\<Sum>p\<in>UNIV. mscale (A $ fst p $ snd p) (unit_matrix p))" by (intro vec_eq_iff[THEN iffD2] allI)
      moreover have "(\<Sum>p\<in>UNIV. mscale (A $ fst p $ snd p) (unit_matrix p)) \<in> mspace.span (range unit_matrix)"
        by (intro mspace.span_sum mspace.span_scale mspace.span_base) simp
      ultimately show ?thesis by simp
    qed
    thus ?thesis by blast
  qed
qed

lemma dim_matrices: "mspace.dim (UNIV :: (complex ^ 'n::finite ^ 'm::finite) set) = CARD('m) * CARD('n)"
  unfolding mspace.dim_UNIV card_image[OF unit_matrix_inj] by simp

section \<open>Orthogonal complements\<close>

lemma hs_mscale: "hs (mscale c A) B = cnj c * hs A B" "hs A (mscale c B) = c * hs A B" for A B :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: hs_def sum_distrib_left mult_ac)

lemma hs_plus: "hs (A + B) C = hs A C + hs B C" "hs C (A + B) = hs C A + hs C B" for A B C :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: hs_def sum.distrib algebra_simps)

lemma hs_zero [simp]: "hs 0 A = 0" "hs A 0 = 0" for A :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: hs_def)

definition perp :: "(complex ^ 'd::finite ^ 'd) set \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "perp S = {B. \<forall>A\<in>S. hs A B = 0}"

lemma subspace_perp: "mspace.subspace (perp S)"
  unfolding mspace.subspace_def perp_def by (simp add: hs_plus hs_mscale)

lemma perp_span: "perp (mspace.span S) = perp S"
proof
  show "perp (mspace.span S) \<subseteq> perp S" unfolding perp_def using mspace.span_base by blast
  show "perp S \<subseteq> perp (mspace.span S)"
  proof
    fix B assume B: "B \<in> perp S"
    have "hs A B = 0" if "A \<in> mspace.span S" for A
      using that
    proof (induction rule: mspace.span_induct)
      case base
      show ?case unfolding mspace.subspace_def by (simp add: hs_plus hs_mscale)
    next
      case (step A) thus ?case using B by (simp add: perp_def)
    qed
    thus "B \<in> perp (mspace.span S)" by (simp add: perp_def)
  qed
qed

lemma mscale_real: "mscale (of_real r) A = r *\<^sub>R A"
  by (simp add: vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])

lemma real_subspace: "mspace.subspace S \<Longrightarrow> subspace S"
  unfolding mspace.subspace_def subspace_def mscale_real[symmetric] by blast

lemma perp_decomposition:
  assumes S: "mspace.subspace S"
  shows "\<exists>A\<in>S. \<exists>B\<in>perp S. C = A + B"
proof -
  obtain A B where A: "A \<in> span S" and B: "\<And>w. w \<in> span S \<Longrightarrow> orthogonal B w" and C: "C = A + B"
    using orthogonal_subspace_decomp_exists[of S C] by blast
  have sp: "span S = S" using real_subspace[OF S] by (simp add: span_eq_iff)
  have "hs W B = 0" if W: "W \<in> S" for W
  proof -
    have "mscale \<i> W \<in> S" using S W unfolding mspace.subspace_def by blast
    hence "Re (hs W B) = 0" "Re (hs (mscale \<i> W) B) = 0" using B[of W] B[of "mscale \<i> W"] W unfolding sp orthogonal_def inner_hs[symmetric] by (simp_all add: inner_commute)
    thus ?thesis unfolding hs_mscale by (simp add: complex_eq_iff)
  qed
  thus ?thesis using A C unfolding sp by (auto simp: perp_def)
qed

lemma hs_self_zero: "hs A A = 0 \<longleftrightarrow> A = 0"
proof -
  have "hs A A = 0 \<Longrightarrow> A \<bullet> A = 0" by (simp add: inner_hs)
  thus ?thesis by auto
qed

lemma perp_perp: "perp (perp S) = S" if S: "mspace.subspace S"
proof
  show "S \<subseteq> perp (perp S)"
  proof
    fix A assume A: "A \<in> S"
    have "hs B A = 0" if "B \<in> perp S" for B using that A hs_commute[of B A] by (simp add: perp_def)
    thus "A \<in> perp (perp S)" by (simp add: perp_def)
  qed
  show "perp (perp S) \<subseteq> S"
  proof
    fix C assume C: "C \<in> perp (perp S)"
    obtain A B where AB: "A \<in> S" "B \<in> perp S" "C = A + B" using perp_decomposition[OF S] by blast
    have "hs B C = 0" using C AB(2) by (simp add: perp_def)
    moreover have "hs B A = 0" using AB(1,2) hs_commute[of B A] by (simp add: perp_def)
    ultimately have "hs B B = 0" unfolding AB(3) hs_plus by simp
    thus "C \<in> S" using AB by (simp add: hs_self_zero)
  qed
qed

lemma perp_eq_iff: "mspace.subspace S \<Longrightarrow> mspace.subspace T \<Longrightarrow> perp S = perp T \<longleftrightarrow> S = T"
  using perp_perp by metis

lemma perp_antimono_iff: "mspace.subspace S \<Longrightarrow> mspace.subspace T \<Longrightarrow> perp T \<subseteq> perp S \<longleftrightarrow> S \<subseteq> T"
proof
  assume S: "mspace.subspace S" "mspace.subspace T" "perp T \<subseteq> perp S"
  hence "perp (perp S) \<subseteq> perp (perp T)" unfolding perp_def by blast
  thus "S \<subseteq> T" using perp_perp S by metis
next
  show "S \<subseteq> T \<Longrightarrow> perp T \<subseteq> perp S" unfolding perp_def by blast
qed

lemma dim_perp: "mspace.dim S + mspace.dim (perp S) = CARD('d) * CARD('d)" if S: "mspace.subspace S" for S :: "(complex ^ 'd::finite ^ 'd) set"
proof -
  have "{A + B |A B. A \<in> S \<and> B \<in> perp S} = UNIV" using perp_decomposition[OF S] by blast
  moreover have "S \<inter> perp S = {0}"
  proof -
    have "A = 0" if "A \<in> S" "A \<in> perp S" for A using that by (simp add: perp_def flip: hs_self_zero)
    thus ?thesis using mspace.subspace_0[OF S] mspace.subspace_0[OF subspace_perp] by blast
  qed
  ultimately show ?thesis using mspace.dim_sums_Int[OF S subspace_perp[of S]] dim_matrices[where 'm = 'd and 'n = 'd] by simp
qed

end
