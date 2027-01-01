theory Common_Outputs
  imports "HOL-Number_Theory.Cong"
begin

section \<open>Common outputs after k steps\<close>

text \<open>Two symbols $x,y$ have a common output after $k$ steps of the relation $E$.\<close>

definition common_output :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "common_output E k x y \<longleftrightarrow> (\<exists>z. (E ^^ k) x z \<and> (E ^^ k) y z)"

lemma common_output_0 [simp]: "common_output E 0 x y \<longleftrightarrow> x = y"
  by (auto simp: common_output_def)

lemma relpowp_Suc_first: "(E ^^ Suc k) x z \<longleftrightarrow> (\<exists>y. E x y \<and> (E ^^ k) y z)"
  by (metis relpowp_Suc_D2 relpowp_Suc_I2)

lemma common_output_Suc: "common_output E (Suc k) x y \<longleftrightarrow> (\<exists>u v. E x u \<and> E y v \<and> common_output E k u v)"
  unfolding common_output_def relpowp_Suc_first by blast

lemma common_output_sym: "common_output E k x y \<Longrightarrow> common_output E k y x"
  by (auto simp: common_output_def)

lemma common_output_step:
  assumes "\<And>z. \<exists>w. E z w" "common_output E k x y"
  shows "common_output E (Suc k) x y"
proof -
  obtain z where z: "(E ^^ k) x z" "(E ^^ k) y z" using assms(2) by (auto simp: common_output_def)
  obtain w where "E z w" using assms(1) by blast
  thus ?thesis unfolding common_output_def using z by (meson relpowp_Suc_I)
qed

subsection \<open>Two cycles\<close>

datatype symbol = P nat | Q nat | R | T

text \<open>The cycles $p_i$, $i$ modulo $a$, and $q_j$, $j$ modulo $b$, the symbol $r$, and the symbol $s$, here \<open>T\<close>.  The set $J$
contains the $j$ with an arrow $s\to q_j$, \<open>r\<close> tells whether the symbol $r$ is used, and \<open>e\<close> whether there is an arrow $s\to p_1$.\<close>

fun arrow :: "nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> symbol \<Rightarrow> symbol \<Rightarrow> bool" where
  "arrow a b J r e (P i) z \<longleftrightarrow> z = P (Suc i mod a) \<or> i = 0 \<and> (z = Q 0 \<or> r \<and> z = R)"
| "arrow a b J r e (Q j) z \<longleftrightarrow> z = Q (Suc j mod b)"
| "arrow a b J r e R z \<longleftrightarrow> z = R"
| "arrow a b J r e T z \<longleftrightarrow> (\<exists>j\<in>J. z = Q j) \<or> r \<and> z = R \<or> e \<and> z = P (1 mod a)"

definition symbols :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> symbol set" where
  "symbols a b r = P ` {..<a} \<union> Q ` {..<b} \<union> {T} \<union> (if r then {R} else {})"

lemma card_symbols: "card (symbols a b r) = a + b + 1 + (if r then 1 else 0)"
proof -
  have "card (P ` {..<a} \<union> Q ` {..<b}) = a + b"
    by (subst card_Un_disjoint) (auto simp: card_image inj_on_def)
  thus ?thesis unfolding symbols_def by (subst card_Un_disjoint; (subst card_Un_disjoint)?) auto
qed

lemma finite_symbols: "finite (symbols a b r)"
  by (simp add: symbols_def)

lemma arrow_symbols:
  assumes "a > 0" "b > 0" "J \<subseteq> {..<b}" "x \<in> symbols a b r" "arrow a b J r e x z"
  shows "z \<in> symbols a b r"
  using assms by (cases x) (auto simp: symbols_def split: if_splits)

lemma arrow_total: "\<exists>z. arrow a b J r e x z" if "r \<or> J \<noteq> {}"
  using that by (cases x) auto

lemma cycle_q: "j < b \<Longrightarrow> (arrow a b J r e ^^ k) (Q j) z \<longleftrightarrow> z = Q ((j + k) mod b)"
proof (induction k arbitrary: z)
  case (Suc k)
  thus ?case by (auto simp: relcompp_apply mod_Suc_eq)
qed auto

lemma cycle_r: "(arrow a b J r e ^^ k) R z \<longleftrightarrow> z = R"
  by (induction k arbitrary: z) (auto simp: relcompp_apply)

lemma symbol_ex: "(\<exists>y. F y) \<longleftrightarrow> (\<exists>n. F (P n)) \<or> (\<exists>n. F (Q n)) \<or> F R \<or> F T"
  by (metis symbol.exhaust)

lemma ex_less_Suc: "(\<exists>\<sigma><Suc k. H \<sigma>) \<longleftrightarrow> H k \<or> (\<exists>\<sigma><k. H \<sigma>)"
  by (auto simp: less_Suc_eq)

lemma relpowp_last: "(E ^^ Suc k) x z \<longleftrightarrow> (\<exists>y. (E ^^ k) x y \<and> E y z)"
  by (simp add: relcompp_apply)

lemma cycle_p_T: "\<not> (arrow a b J r e ^^ k) (P i) T"
proof (cases k)
  case (Suc n)
  show ?thesis unfolding Suc relpowp_last symbol_ex by simp
qed simp

lemma cycle_p_P: "i < a \<Longrightarrow> (arrow a b J r e ^^ k) (P i) (P j) \<longleftrightarrow> j = (i + k) mod a"
proof (induction k arbitrary: j)
  case (Suc k)
  show ?case unfolding relpowp_last symbol_ex Suc.IH[OF Suc.prems] by (simp add: cycle_p_T mod_Suc_eq)
qed auto

lemma cycle_p_R: "i < a \<Longrightarrow> (arrow a b J r e ^^ k) (P i) R \<longleftrightarrow> r \<and> (\<exists>\<sigma><k. (i + \<sigma>) mod a = 0)"
proof (induction k)
  case (Suc k)
  show ?case unfolding relpowp_last symbol_ex ex_less_Suc Suc.IH[OF Suc.prems] cycle_p_P[OF Suc.prems] by (auto simp: cycle_p_T)
qed simp

lemma cycle_p_Q: "i < a \<Longrightarrow> (arrow a b J r e ^^ k) (P i) (Q m) \<longleftrightarrow> (\<exists>\<sigma><k. (i + \<sigma>) mod a = 0 \<and> m = (k - \<sigma> - 1) mod b)"
proof (induction k arbitrary: m)
  case (Suc k)
  have s: "Suc ((k - \<sigma> - 1) mod b) mod b = (Suc k - \<sigma> - 1) mod b" if "\<sigma> < k" for \<sigma>
  proof -
    have "Suc (k - \<sigma> - 1) = Suc k - \<sigma> - 1" using that by simp
    thus ?thesis by (metis mod_Suc_eq)
  qed
  have "(\<exists>n. (\<exists>\<sigma><k. (i + \<sigma>) mod a = 0 \<and> n = (k - \<sigma> - 1) mod b) \<and> m = Suc n mod b) \<longleftrightarrow> (\<exists>\<sigma><k. (i + \<sigma>) mod a = 0 \<and> m = (Suc k - \<sigma> - 1) mod b)"
    using s by metis
  thus ?case unfolding relpowp_last symbol_ex ex_less_Suc Suc.IH[OF Suc.prems] cycle_p_P[OF Suc.prems] by (auto simp: cycle_p_T)
qed simp

lemma arrow_same: "x \<noteq> T \<Longrightarrow> (arrow a b J r e ^^ k) x z \<longleftrightarrow> (arrow a b J r e' ^^ k) x z"
proof (induction k arbitrary: x)
  case (Suc k)
  have "arrow a b J r e x y \<longleftrightarrow> arrow a b J r e' x y" "arrow a b J r e' x y \<Longrightarrow> y \<noteq> T" for y using Suc.prems by (cases x; auto)+
  thus ?case unfolding relpowp_Suc_first using Suc.IH by metis
qed simp

lemma arrow_from_T:
  "(arrow a b J r True ^^ Suc k) T z \<longleftrightarrow> (arrow a b J r False ^^ Suc k) T z \<or> (arrow a b J r False ^^ k) (P (1 mod a)) z"
proof -
  have "arrow a b J r True T y \<longleftrightarrow> arrow a b J r False T y \<or> y = P (1 mod a)" "arrow a b J r True T y \<Longrightarrow> y \<noteq> T" for y by auto
  thus ?thesis unfolding relpowp_Suc_first using arrow_same[where e = True and e' = False] by metis
qed

text \<open>It is enough to compare the common outputs of $s$ and a symbol $x\neq s$.\<close>

lemma compare_common_outputs:
  assumes "\<And>x z. x \<in> symbols a b r \<Longrightarrow> x \<noteq> T \<Longrightarrow> (arrow a b J r False ^^ k) (P (1 mod a)) z \<Longrightarrow> (arrow a b J r False ^^ Suc k) x z
      \<Longrightarrow> common_output (arrow a b J r False) (Suc k) T x"
    and x: "x \<in> symbols a b r" and y: "y \<in> symbols a b r" and ne: "\<exists>z. (arrow a b J r False ^^ Suc k) T z"
  shows "common_output (arrow a b J r True) (Suc k) x y \<longleftrightarrow> common_output (arrow a b J r False) (Suc k) x y"
proof -
  let ?E = "arrow a b J r False" and ?F = "arrow a b J r True"
  have T: "common_output ?F (Suc k) T x \<longleftrightarrow> common_output ?E (Suc k) T x" if "x \<in> symbols a b r" "x \<noteq> T" for x
  proof -
    have "(?F ^^ Suc k) x z \<longleftrightarrow> (?E ^^ Suc k) x z" for z by (rule arrow_same[OF that(2)])
    thus ?thesis unfolding common_output_def arrow_from_T using assms(1)[OF that] unfolding common_output_def by blast
  qed
  have TT: "common_output ?F (Suc k) T T" "common_output ?E (Suc k) T T" unfolding common_output_def arrow_from_T using ne by blast+
  consider "x \<noteq> T" "y \<noteq> T" | "x = T" "y = T" | "x = T" "y \<noteq> T" | "x \<noteq> T" "y = T" by blast
  thus ?thesis
  proof cases
    case 1 thus ?thesis unfolding common_output_def using arrow_same[OF 1(1)] arrow_same[OF 1(2)] by metis
  next
    case 2 thus ?thesis using TT by simp
  next
    case 3 thus ?thesis using T[OF y] by simp
  next
    case 4 thus ?thesis using T[OF x] common_output_sym by metis
  qed
qed

end
