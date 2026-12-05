# Rodada 78 · Mover um pai com folhas nas duas orientações

A conjectura de Sumner pede uma imersão de toda árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$. A rodada resolve uma questão auxiliar de H3. Dada uma nova posição legal para um pai, podemos decidir exatamente quantas folhas cabem, mesmo que todas as outras folhas mudem de posição. Também provamos uma condição suficiente para encontrar pelo menos uma posição boa. Continua em aberto deduzir a existência de um reparo a partir apenas das hipóteses de H3. [Conjectura](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Etapa H3](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3)

## Três emparelhamentos para testar uma posição

Considere uma imersão do núcleo com o pai $q$ recolocado em $z$, respeitando as arestas do núcleo. Sejam $U$ as posições livres, $A$ os vizinhos de saída de $z$ em $U$ e $B$ os vizinhos de entrada. O torneio particiona $U$ em $A$ e $B$. Denote por $a,b$ os números de folhas de $q$ que precisam, respectivamente, de uma posição em $A,B$. Para $S\subseteq U$, seja $r(S)$ o número máximo de folhas **dos demais pais** que podem ser colocadas em $S$ respeitando todas as suas incidências.

O número máximo de folhas de todos os pais que cabem nessa colocação do núcleo é

$$
\min\bigl\{a+b+r(U),\; |A|+b+r(B),\; |B|+a+r(A),\; |U|\bigr\}.
$$

Assim, se a colocação anterior aceitava no máximo $m$ folhas, há ganho exatamente quando cada termo é pelo menos $m+1$. Na ordem de Sumner, $|U|=\ell+n-2\ge\ell$, onde $\ell$ é o número total de folhas. Para completar a árvore bastam as três primeiras desigualdades com alvo $\ell$. Uma pode ser verificada com um emparelhamento diferente das outras. A equivalência com uma única imersão completa é o conteúdo de `full_relocation_at_sumner`. [Fórmula geral](Sumner_TwoBlockRank.lean) · [Troca do pai e extensão parcial](Sumner_MixedParent.lean) · [Extensão completa na ordem de Sumner](Sumner_FullRelocation.lean)

**Prova.** Uma cobertura mínima por folhas e posições tem o mesmo tamanho que um emparelhamento máximo. Se um grupo de folhas tem o mesmo conjunto $A$ de candidatos, toda cobertura contém todas as folhas do grupo ou todas as posições de $A$. No primeiro caso pagamos pelo grupo inteiro e continuamos com os demais. No segundo pagamos por $A$ e retiramos essas posições das demais folhas. Aplicar essa identidade duas vezes produz os quatro termos. O código recupera a cobertura a partir da busca alternante da rodada 73. Para os demais pais, as listas de candidatos podem ser calculadas antes de escolher $z$ e reutilizadas após remover apenas $z$. [Cobertura e identidade de um grupo](Sumner_LeafCovers.lean) · [Busca alternante reutilizada](../73/Sumner_UsefulSites.lean)

## Quando existe um destino que funciona

Escolha um conjunto $Z$ de posições onde o pai pode ser recolocado sem violar as arestas do núcleo. Se $a,b>0$ e $|Z|\ge 2(a+b)-1$, há um vértice de $Z$ com pelo menos $a$ saídas e $b$ entradas dentro de $Z$. Se $r$ folhas dos demais pais puderem ser emparelhadas fora de $Z$, o lema garante uma extensão por pelo menos $a+b+r$ folhas. Em particular, há uma cópia completa quando todas as folhas dos demais pais cabem fora de $Z$. O teorema Lean inclui as multiplicidades nulas, com o limiar escrito como $(2a-1)+(2b-1)<|Z|$ em aritmética natural. A seleção do vértice reutiliza o lema de graus da rodada 14. [Condição suficiente e prova](Sumner_ReservedParent.lean) · [Seleção de graus](../14/Sumner_Attachment.lean)

## Os dois torneios da rodada 77

Usamos a mesma árvore de 17 vértices e os mesmos dois torneios de 32. Em ambos, a colocação inicial comporta sete das oito folhas. Cada linha abaixo desloca apenas o pai indicado para uma das 23 posições livres e mantém os oito outros vértices do núcleo no lugar. A equivalência `complete_iff` quantifica sobre todas as imersões das folhas. [Certificados e classificação em Lean](Sumner_ParentMoves17.lean) · [Instâncias da rodada 77](../77/README.md)

| Pai | Folhas de saída / entrada | Primeiro torneio | Segundo torneio |
|---:|:---:|:---|:---|
| 0 | 2 / 1 | 9–31 (23) | 9–11 (3) |
| 2 | 0 / 1 | Nenhuma | 12–31 (20) |
| 6 | 0 / 1 | Nenhuma | Nenhuma |
| 8 | 2 / 1 | 9–31 (23) | 9–31 (23) |

Das 184 escolhas de torneio, pai e posição, 92 completam a árvore. Nestes exemplos, toda troca que respeita o núcleo admite as oito folhas. No segundo torneio, para o pai 8, o conjunto $Z=\{12,13,14,15,16\}$ satisfaz as hipóteses do lema de existência. As outras cinco folhas cabem em $9,10,17,18,19$. O Lean deduz uma extensão completa pelo lema geral. A verificação independente identifica 13 e 14 como os centros que têm as duas saídas e a entrada dentro de $Z$. Para o pai 0 há apenas três destinos livres legais, todos bem-sucedidos. Isso delimita o que se pode deduzir exigindo cinco destinos livres. [Aplicação de cinco posições](Sumner_Pool17.lean)

## Alcance e continuidade

O critério necessário e suficiente é uma especialização da dualidade clássica de emparelhamento bipartido. O avanço do projeto é a redução a três emparelhamentos dos demais pais, a ligação com as restrições do núcleo e uma garantia de existência em um conjunto de destinos. Consultamos as provas de Hall da Mathlib 4.8.0, as rodadas 45 e 71–77, o registro do problema, sua etapa H3 e a formulação clássica de Kőnig. A rodada 45 aloca dois grupos e a 71 trata um reparo com grupos homogêneos. Aqui o pai móvel pode ter ambas as orientações e os demais pais podem ter incidências arbitrárias. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) · [Schrijver, *A Course in Combinatorial Optimization*, teorema de Kőnig](https://www-users.cse.umn.edu/~reiner/Classes/Schrijver2004.pdf) · [R45](../45/Sumner_TwoLeafPools.lean) · [R71](../71/Sumner_HallRepair.lean)

**Próxima questão.** Para um pai terminal com poucos destinos legais, testar se a antiga posição do pai ou um vizinho externo atende a uma das orientações. Descontada essa folha, procurar um destino para a outra orientação e controlar a perda de emparelhamento dos demais pais. O pai 0 no segundo torneio fornece um teste com três destinos. A estratégia geral ainda precisa mostrar que algum pai ou alguma nova colocação do núcleo satisfaz uma condição de ganho.

## Verificação

Com Lean 4.8.0 e o cache do projeto no caminho de busca, executar, a partir da raiz:

```sh
python rodadas/34/verify.py rodadas/78 --cached
python rodadas/78/verify_mixed_parent.py
```

O Lean 4.8.0 compilou os sete módulos. A auditoria dos 15 teoremas públicos encontrou somente axiomas padrão de Lean/Mathlib. O kernel revalidou 70 declarações lógicas, incluindo as provas privadas. O teste independente usa caminhos aumentantes para conferir a fórmula em 65.536 tabuleiros pequenos e nos 184 deslocamentos dos exemplos. [Auditoria](Sumner_Audit78.lean) · [Replay](Sumner_Replay78.lean) · [Teste independente](verify_mixed_parent.py) · [Registro da verificação](verification.log)
