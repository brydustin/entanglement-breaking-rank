theory Powers_Of_Channels
  imports Same_Operator_System
begin

section \<open>The operator systems of the powers of a channel\<close>

text \<open>Put $S_0=\mathbb CI$ and $S_{k+1}=\mathrm{span}\{A_i^*XA_j:X\in S_k\}$.  This is the operator system of $\Phi^k$.\<close>

fun power_system :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> nat \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "power_system A 0 = mspace.span {mat 1}"
| "power_system A (Suc k) = mspace.span {adj (A i) ** X ** A j |i j X. X \<in> power_system A k}"

fun word :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> 'k list \<Rightarrow> complex ^ 'd ^ 'd" where
  "word A [] = mat 1"
| "word A (i # w) = word A w ** A i"

definition words :: "nat \<Rightarrow> 'k::finite list set" where
  "words k = {w. length w = k}"

lemma finite_words [simp]: "finite (words k :: 'k::finite list set)"
  using finite_lists_length_eq[of "UNIV :: 'k set" k] by (simp add: words_def)

lemma words_0 [simp]: "words 0 = {[]}"
  by (auto simp: words_def)

lemma sum_words_Suc: "(\<Sum>w\<in>words (Suc k). f w) = (\<Sum>i\<in>UNIV. \<Sum>w\<in>words k. f (i # w))" for f :: "'k::finite list \<Rightarrow> 'a::comm_monoid_add"
proof -
  have "(words (Suc k) :: 'k list set) = (\<lambda>(i, w). i # w) ` (UNIV \<times> words k)" by (auto simp: words_def image_iff length_Suc_conv)
  moreover have "inj_on (\<lambda>(i, w). i # w) (UNIV \<times> (words k :: 'k list set))" by (auto simp: inj_on_def)
  ultimately show ?thesis by (simp add: sum.reindex sum.cartesian_product case_prod_unfold o_def)
qed

lemma adj_one [simp]: "adj (mat 1) = mat 1"
  by (simp add: adj_def mat_def vec_eq_iff)

lemma power_map_words: "(kraus_map A ^^ k) X = (\<Sum>w\<in>words k. word A w ** X ** adj (word A w))"
proof (induction k arbitrary: X)
  case 0
  show ?case by simp
next
  case (Suc k)
  have "(kraus_map A ^^ Suc k) X = (kraus_map A ^^ k) (kraus_map A X)" by (simp only: funpow_Suc_right o_def)
  also have "\<dots> = (\<Sum>w\<in>words k. \<Sum>i\<in>UNIV. word A (i # w) ** X ** adj (word A (i # w)))"
    unfolding Suc kraus_map_def matrix_sum_mult by (simp add: adj_mult matrix_mul_assoc)
  also have "\<dots> = (\<Sum>w\<in>words (Suc k). word A w ** X ** adj (word A w))" unfolding sum_words_Suc by (rule sum.swap)
  finally show ?case .
qed

lemma words_isometry: "channel A \<Longrightarrow> (\<Sum>w\<in>words k. adj (word A w) ** word A w) = mat 1"
proof (induction k)
  case 0
  show ?case by simp
next
  case (Suc k)
  have "(\<Sum>w\<in>words (Suc k). adj (word A w) ** word A w) = (\<Sum>i\<in>UNIV. adj (A i) ** (\<Sum>w\<in>words k. adj (word A w) ** word A w) ** A i)"
    unfolding sum_words_Suc matrix_sum_mult by (simp add: adj_mult matrix_mul_assoc)
  thus ?case using Suc by (simp add: channel_def)
qed

subsection \<open>Spans of images\<close>

lemma map_into_span:
  assumes add: "\<And>x y. f (x + y) = f x + f y" and sc: "\<And>c x. f (mscale c x) = mscale (g c) (f x)"
    and X: "X \<in> mspace.span G" and G: "\<And>x. x \<in> G \<Longrightarrow> f x \<in> mspace.span H"
  shows "f X \<in> mspace.span H"
  using X
proof (induction rule: mspace.span_induct_alt)
  case base
  have "f 0 = 0" using add[of 0 0] by simp
  thus ?case by (simp add: mspace.span_zero)
next
  case (step c x y)
  thus ?case unfolding add sc by (simp add: mspace.span_add mspace.span_scale G)
qed

lemma mult_add: "(A + B) ** C = A ** C + B ** C" "C ** (A + B) = C ** A + C ** B" for A B C :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: matrix_matrix_mult_def vec_eq_iff sum.distrib algebra_simps)

lemma mult_mscale: "mscale c A ** B = mscale c (A ** B)" "A ** mscale c B = mscale c (A ** B)" "adj (mscale c A) = mscale (cnj c) (adj A)"
  for A B :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: matrix_matrix_mult_def adj_def vec_eq_iff sum_distrib_left mult_ac)

lemma sandwich_in_span:
  fixes X U V :: "complex ^ 'd::finite ^ 'd"
  assumes X: "X \<in> mspace.span G" and G: "\<And>x. x \<in> G \<Longrightarrow> adj U ** x ** V \<in> mspace.span H"
  shows "adj U ** X ** V \<in> mspace.span H"
  by (rule map_into_span[where f = "\<lambda>x. adj U ** x ** V" and g = "\<lambda>c. c", OF _ _ X G]) (simp_all add: mult_add mult_mscale)

lemma products_in_span:
  fixes U V :: "complex ^ 'd::finite ^ 'd"
  assumes U: "U \<in> mspace.span G" and V: "V \<in> mspace.span G" and G: "\<And>x y. x \<in> G \<Longrightarrow> y \<in> G \<Longrightarrow> adj x ** y \<in> mspace.span H"
  shows "adj U ** V \<in> mspace.span H"
proof -
  have "adj x ** V \<in> mspace.span H" if "x \<in> G" for x
  proof (rule map_into_span[where f = "\<lambda>y. adj x ** y" and g = "\<lambda>c. c", OF _ _ V])
    show "adj x ** y \<in> mspace.span H" if "y \<in> G" for y by (rule G[OF \<open>x \<in> G\<close> that])
  qed (simp_all add: mult_add mult_mscale)
  thus ?thesis
    by (intro map_into_span[where f = "\<lambda>x. adj x ** V" and g = cnj, OF _ _ U]) (simp_all add: mult_add mult_mscale adj_add)
qed

lemma power_system_words: "power_system A k = mspace.span {adj (word A v) ** word A w |v w. v \<in> words k \<and> w \<in> words k}"
proof (induction k)
  case 0
  show ?case by simp
next
  case (Suc k)
  let ?G = "{adj (word A v) ** word A w |v w. v \<in> words k \<and> w \<in> words k}" and ?H = "{adj (word A v) ** word A w |v w. v \<in> words (Suc k) \<and> w \<in> words (Suc k)}"
  have a: "adj (A i) ** (adj (word A v) ** word A w) ** A j = adj (word A (i # v)) ** word A (j # w)" for i j v w
    by (simp add: adj_mult matrix_mul_assoc)
  show ?case
  proof
    have "adj (A i) ** X ** A j \<in> mspace.span ?H" if "X \<in> power_system A k" for i j X
    proof (rule sandwich_in_span)
      show "X \<in> mspace.span ?G" using that Suc by simp
      fix x assume "x \<in> ?G"
      then obtain v w where vw: "x = adj (word A v) ** word A w" "v \<in> words k" "w \<in> words k" by blast
      have "i # v \<in> words (Suc k)" "j # w \<in> words (Suc k)" using vw(2,3) by (simp_all add: words_def)
      thus "adj (A i) ** x ** A j \<in> mspace.span ?H" unfolding vw(1) a by (intro mspace.span_base) blast
    qed
    thus "power_system A (Suc k) \<subseteq> mspace.span ?H"
      unfolding power_system.simps by (intro mspace.span_minimal mspace.subspace_span) blast
    have "?H \<subseteq> power_system A (Suc k)"
    proof
      fix y assume "y \<in> ?H"
      then obtain v w where vw: "y = adj (word A v) ** word A w" "v \<in> words (Suc k)" "w \<in> words (Suc k)" by blast
      obtain i v' j w' where s: "v = i # v'" "v' \<in> words k" "w = j # w'" "w' \<in> words k" using vw(2,3) by (auto simp: words_def length_Suc_conv)
      have "adj (word A v') ** word A w' \<in> power_system A k" unfolding Suc using s by (intro mspace.span_base) blast
      moreover have "y = adj (A i) ** (adj (word A v') ** word A w') ** A j" unfolding vw(1) s a ..
      ultimately show "y \<in> power_system A (Suc k)" unfolding power_system.simps by (intro mspace.span_base) blast
    qed
    thus "mspace.span ?H \<subseteq> power_system A (Suc k)" by (intro mspace.span_minimal) simp_all
  qed
qed

subsection \<open>Two families of Kraus operators of the same map\<close>

lemma choi_form_set:
  fixes F :: "'i \<Rightarrow> complex ^ 'd::finite ^ 'd"
  shows "hs Z (choi_operator (\<lambda>X. \<Sum>i\<in>I. F i ** X ** adj (F i)) Z) = of_real (\<Sum>i\<in>I. (cmod (hs (F i) Z))\<^sup>2)"
proof -
  have one: "(\<lambda>X. M ** X ** adj M) = kraus_map (\<lambda>_ :: 1. M)" for M :: "complex ^ 'd ^ 'd" by (simp add: kraus_map_def fun_eq_iff)
  have "choi_operator (\<lambda>X. \<Sum>i\<in>I. F i ** X ** adj (F i)) Z = (\<Sum>i\<in>I. choi_operator (\<lambda>X. F i ** X ** adj (F i)) Z)"
  proof (induction I rule: infinite_finite_induct)
    case (insert i I) thus ?case by (simp add: choi_operator_def vec_eq_iff distrib_right sum.distrib)
  qed (simp_all add: choi_operator_def vec_eq_iff)
  thus ?thesis unfolding one by (simp add: hs_sum_right choi_form_kraus)
qed

lemma same_map_same_span:
  fixes F :: "'i \<Rightarrow> complex ^ 'd::finite ^ 'd" and G :: "'j \<Rightarrow> complex ^ 'd ^ 'd"
  assumes "finite I" "finite J" and e: "\<And>X. (\<Sum>i\<in>I. F i ** X ** adj (F i)) = (\<Sum>j\<in>J. G j ** X ** adj (G j))"
  shows "mspace.span (F ` I) = mspace.span (G ` J)"
proof -
  have "complex_of_real (\<Sum>i\<in>I. (cmod (hs (F i) Z))\<^sup>2) = of_real (\<Sum>j\<in>J. (cmod (hs (G j) Z))\<^sup>2)" for Z
    unfolding choi_form_set[symmetric] e ..
  hence s: "(\<Sum>i\<in>I. (cmod (hs (F i) Z))\<^sup>2) = (\<Sum>j\<in>J. (cmod (hs (G j) Z))\<^sup>2)" for Z by (simp only: of_real_eq_iff)
  have "(\<Sum>i\<in>I. (cmod (hs (F i) Z))\<^sup>2) = 0 \<longleftrightarrow> Z \<in> perp (F ` I)" "(\<Sum>j\<in>J. (cmod (hs (G j) Z))\<^sup>2) = 0 \<longleftrightarrow> Z \<in> perp (G ` J)" for Z
    unfolding perp_def using assms(1,2) by (simp_all add: sum_nonneg_eq_0_iff)
  hence "perp (F ` I) = perp (G ` J)" unfolding s by blast
  hence "perp (mspace.span (F ` I)) = perp (mspace.span (G ` J))" unfolding perp_span .
  thus ?thesis by (simp only: perp_eq_iff[OF mspace.subspace_span mspace.subspace_span])
qed

theorem operator_system_power:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  assumes "kraus_map B = kraus_map A ^^ k"
  shows "operator_system B = power_system A k"
proof -
  have "(\<Sum>i\<in>UNIV. B i ** X ** adj (B i)) = (\<Sum>w\<in>words k. word A w ** X ** adj (word A w))" for X
    using fun_cong[OF assms, of X] unfolding power_map_words by (simp add: kraus_map_def)
  hence sp: "mspace.span (range B) = mspace.span (word A ` words k)" by (intro same_map_same_span) simp_all
  let ?H = "{adj (word A v) ** word A w |v w. v \<in> words k \<and> w \<in> words k}"
  show ?thesis
    unfolding power_system_words operator_system_def
  proof
    have "products B p \<in> mspace.span ?H" for p
      unfolding products_def
    proof (rule products_in_span)
      show "B (fst p) \<in> mspace.span (word A ` words k)" "B (snd p) \<in> mspace.span (word A ` words k)"
        unfolding sp[symmetric] by (rule mspace.span_base, rule rangeI)+
      fix x y assume "x \<in> word A ` words k" "y \<in> word A ` words k"
      thus "adj x ** y \<in> mspace.span ?H" by (intro mspace.span_base) blast
    qed
    thus "mspace.span (range (products B)) \<subseteq> mspace.span ?H" by (intro mspace.span_minimal) auto
    have "adj (word A v) ** word A w \<in> mspace.span (range (products B))" if "v \<in> words k" "w \<in> words k" for v w
    proof (rule products_in_span)
      show "word A v \<in> mspace.span (range B)" "word A w \<in> mspace.span (range B)"
        unfolding sp using that by (auto intro: mspace.span_base)
      fix x y assume "x \<in> range B" "y \<in> range B"
      then obtain i j where "x = B i" "y = B j" by blast
      hence "adj x ** y = products B (i, j)" by (simp add: products_def)
      thus "adj x ** y \<in> mspace.span (range (products B))" by (simp add: mspace.span_base)
    qed
    thus "mspace.span ?H \<subseteq> mspace.span (range (products B))" by (intro mspace.span_minimal) auto
  qed
qed

subsection \<open>The sequence of systems\<close>

lemma subspace_power_system: "mspace.subspace (power_system A k)"
  by (cases k) simp_all

lemma power_system_sandwich: "X \<in> power_system A k \<Longrightarrow> adj (A i) ** X ** A j \<in> power_system A (Suc k)"
  by (auto intro: mspace.span_base)

lemma power_system_mono_step:
  assumes "power_system A k \<subseteq> power_system A l"
  shows "power_system A (Suc k) \<subseteq> power_system A (Suc l)"
  unfolding power_system.simps by (rule mspace.span_mono) (use assms in blast)

lemma power_system_Suc: "channel A \<Longrightarrow> power_system A k \<subseteq> power_system A (Suc k)"
proof (induction k)
  case 0
  have "adj (A i) ** mat 1 ** A i \<in> power_system A (Suc 0)" for i by (rule power_system_sandwich) (simp add: mspace.span_base)
  hence "(\<Sum>i\<in>UNIV. adj (A i) ** A i) \<in> power_system A (Suc 0)" by (intro mspace.subspace_sum[OF subspace_power_system]) simp
  hence "mat 1 \<in> power_system A (Suc 0)" using 0 by (simp only: channel_def)
  hence "mspace.span {mat 1} \<subseteq> power_system A (Suc 0)" by (intro mspace.span_minimal subspace_power_system) simp
  thus ?case by (simp only: power_system.simps(1))
next
  case (Suc k) thus ?case by (intro power_system_mono_step) simp
qed

lemma power_system_mono: "channel A \<Longrightarrow> k \<le> l \<Longrightarrow> power_system A k \<subseteq> power_system A l"
  by (rule lift_Suc_mono_le[of "power_system A"]) (simp_all add: power_system_Suc del: power_system.simps)

lemma one_in_power_system: "channel A \<Longrightarrow> mat 1 \<in> power_system A k"
  using power_system_mono[of A 0 k] mspace.span_base[of "mat 1" "{mat 1}"] by auto

lemma power_system_constant:
  assumes "power_system A k = power_system A (Suc k)"
  shows "power_system A (k + n) = power_system A k"
proof (induction n)
  case (Suc n)
  have "power_system A (k + Suc n) = power_system A (Suc k)" unfolding add_Suc_right power_system.simps(2) Suc ..
  thus ?case unfolding assms[symmetric] .
qed simp

lemma power_system_adj: "X \<in> power_system A k \<Longrightarrow> adj X \<in> power_system A k"
proof -
  assume X: "X \<in> power_system A k"
  show ?thesis
    unfolding power_system_words
  proof (rule map_into_span[where f = adj and g = cnj, OF _ _ X[unfolded power_system_words]])
    fix x assume "x \<in> {adj (word A v) ** word A w |v w. v \<in> words k \<and> w \<in> words k}"
    then obtain v w where "x = adj (word A v) ** word A w" "v \<in> words k" "w \<in> words k" by blast
    moreover from this(1) have "adj x = adj (word A w) ** word A v" by (simp add: adj_mult)
    ultimately show "adj x \<in> mspace.span {adj (word A v) ** word A w |v w. v \<in> words k \<and> w \<in> words k}"
      by (intro mspace.span_base) blast
  qed (simp_all add: adj_add mult_mscale)
qed

lemma hs_sandwich: "hs (adj U ** X ** V) W = hs X (U ** W ** adj V)" for U V W X :: "complex ^ 'd::finite ^ 'd"
proof -
  have "hs (adj U ** X ** V) W = trace (adj V ** (adj X ** (U ** W)))"
    unfolding trace_mult_hs[of "adj V ** adj X ** U" W, unfolded adj_mult adj_adj, symmetric, folded matrix_mul_assoc] by (simp add: adj_mult matrix_mul_assoc trace_mult_hs)
  also have "\<dots> = trace (adj X ** (U ** W) ** adj V)" by (rule trace_cyclic)
  also have "\<dots> = hs X (U ** W ** adj V)" using trace_mult_hs[of "adj X" "U ** W ** adj V"] by (simp add: matrix_mul_assoc)
  finally show ?thesis .
qed

lemma perp_power_system_Suc: "W \<in> perp (power_system A (Suc k)) \<longleftrightarrow> (\<forall>i j. A i ** W ** adj (A j) \<in> perp (power_system A k))"
proof -
  have "W \<in> perp (power_system A (Suc k)) \<longleftrightarrow> (\<forall>i j X. X \<in> power_system A k \<longrightarrow> hs (adj (A i) ** X ** A j) W = 0)"
    unfolding power_system.simps perp_span unfolding perp_def by blast
  thus ?thesis unfolding hs_sandwich perp_def by blast
qed

end
