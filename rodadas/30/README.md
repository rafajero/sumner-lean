# Rodada 30 · Caminhos voltados para a raiz e a primeira bifurcação

A conjectura de Sumner pede uma imersão injetiva de cada árvore orientada de ordem $n\ge2$ em cada torneio de ordem $2n-2$. Formalizamos a cota para duas classes estruturais e determinamos o limite exato da primeira árvore que escapa aos dois critérios. O enunciado geral continua aberto. [Alvo no Left to Solve](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Rodada 29](../29/README.md)

## 1. Uma raiz fonte e componentes que são caminhos

Fixe uma raiz sem arestas de entrada. Chamamos de **retorno** cada seta de um filho para o pai na árvore enraizada. As componentes dessas setas são caminhos dirigidos se e somente se cada vértice tem no máximo um filho que aponta para ele.

Para qualquer árvore dessa classe, o Lean constrói uma árvore auxiliar em bijeção com os $n$ vértices originais. Para cada componente de retorno, reúne seus vértices como filhos do pai do vértice mais próximo da raiz. Mantém as setas dirigidas do pai ao filho entre componentes e recupera as setas de retorno dentro de cada grupo de irmãos. A mesma imersão preserva todas as setas. O teorema também se aplica quando a orientação inversa satisfaz a condição. Essa construção especializa o procedimento de Dross e Havet, §4, prova do lema 15. [Artigo](https://arxiv.org/abs/1812.05167)

O teorema `Rooting.paths_on` recebe a relação de adjacência nos rótulos originais. A estrutura `Rooting` descreve a árvore subjacente por sua raiz, a função pai e um posto crescente. Numa árvore usual, o pai é o vizinho no caminho único até a raiz e o posto pode ser a distância até ela. `Rooting.arcs_iff` identifica exatamente a orientação de entrada. `SignedTree.sameVertices` fornece a bijeção com a árvore auxiliar. `Rooting.by_reversal` transporta imersões da orientação inversa. [Árvore de entrada](Sumner_InputTree.lean) · [Transformação](Sumner_Flatten.lean) · [Cota de Sumner](Sumner_PathClass.lean)

## 2. Alcance até nove vértices

Contamos classes de isomorfismo de árvores orientadas sem raiz. Um tipo e seu inverso global são contados separadamente quando não são isomorfos. Para aprovar cada tipo, basta uma escolha de raiz e de sentido global. A coluna da bifurcação conta somente as classes adicionais obtidas no passo 3.

| Ordem | Classes | Caminhos | Adicionais com uma bifurcação | Fora dos dois critérios |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 0 | 0 |
| 3 | 3 | 3 | 0 | 0 |
| 4 | 8 | 8 | 0 | 0 |
| 5 | 27 | 27 | 0 | 0 |
| 6 | 91 | 90 | 0 | 1 |
| 7 | 350 | 340 | 6 | 4 |
| 8 | 1.376 | 1.301 | 64 | 11 |
| 9 | 5.743 | 5.262 | 451 | 30 |
| **2–9** | **7.599** | **7.032** | **521** | **46** |

Esta é uma verificação finita em Python. Geramos todas as extensões por uma folha nas duas orientações. Toda árvore de ordem maior que um pode ser reduzida removendo uma folha. Para eliminar duplicatas, usamos a menor codificação recursiva entre todas as raízes, ordenando os filhos por orientação e pelo código da subárvore. A classificação testa todos os vértices e os dois sentidos globais. Duas contagens conferem o número de posições auxiliares, e um teste separado por graus confere as raízes para o critério dos caminhos. Os totais por ordem coincidem com A000238. [Classificador](classify.py) · [Sequência A000238](https://oeis.org/A000238)

## 3. Uma bifurcação e o menor exemplo

Sejam $s$ o número de vértices originais com pelo menos um filho para o qual enviam uma seta e $b$ o número de vértices auxiliares adicionados. A árvore auxiliar tem $n+b$ vértices e exatamente $n+b-s$ terminais. Logo a cota da construção gulosa é $2n+2b-s-1$. Ela cabe em $2n-2$ exatamente quando $s\ge 2b+1$. Para aplicar essa conta, o grupo de cada componente precisa ter espaço para imergi-la. O Lean verifica essa hipótese quando as componentes são caminhos e quando há uma única bifurcação binária. No segundo caso basta adicionar um vértice à componente afetada, e a condição exata para esse orçamento é $s\ge3$. [Contagem exata](Sumner_PathClass.lean) · [Cota para a primeira bifurcação](Sumner_OneFork.lean)

A primeira exceção é a estrela dupla orientada com as cinco setas $0\to1$, $0\to2$, $0\to3$, $4\to1$, $5\to1$. Em suas seis escolhas admissíveis de raiz e sentido, $b=1$ e o maior valor de $s$ é 2. A melhor cota dessa construção é 11. Uma prova por graus dá o limite exato **8**, abaixo de $2n-2=10$. O torneio de Paley de ordem 7, com diferenças $1,2,4$ módulo 7, fornece o limite inferior. Para qualquer seta central, as duas vizinhanças elegíveis têm juntas só três vértices para quatro folhas. O Lean verifica essa propriedade e a equivalência com a imersão que preserva as cinco setas. A obstrução de Paley para essa mesma árvore já foi publicada por Gregory Gutin e Yiming Hao. [Prova por graus e obstrução](Sumner_DoubleStar.lean) · [Imersão rotulada](Sumner_StarLabels.lean) · [Gutin e Hao](https://arxiv.org/abs/2610.02390)

O argumento superior vale para qualquer estrela dupla com $k\ge2$ folhas em cada centro e essas orientações. Bastam $4k$ vértices para a árvore de ordem $2k+2$. Se algum $x$ domina ao menos $2k+1$ vértices, escolhemos entre eles um $y$ dominado por $k$ outros e reservamos mais $k$ para as folhas de $x$. Caso contrário, cada vértice do torneio tem pelo menos $2k-1$ antecessores. Um vértice $x$ com pelo menos $2k$ sucessores tem um sucessor $y$ que domina $k$ deles. Esses $k$ servem de folhas de $x$, e podemos usar $k$ antecessores de $y$ distintos de $x$ como as demais folhas. [Cota para $k$ arbitrário](Sumner_DoubleStar.lean)

## Verificação e continuidade

Usamos o Lean 4.8.0 e a Mathlib v4.8.0 do projeto. Para reproduzir a partir da raiz do repositório com o ambiente da rodada 09 preparado, execute os comandos abaixo. A auditoria das 30 declarações encontrou apenas `propext`, `Classical.choice` e `Quot.sound`. O núcleo revalidou 1.545 declarações na cadeia de dependências. A verificação recompila os módulos da rodada e os arquivos da rodada 29 dos quais dependem, audita as dependências com `#print axioms`, repassa as declarações matemáticas pelo núcleo e executa o censo. [Auditoria](Sumner_Audit30.lean) · [Rechecagem](recheck.py) · [Saída da verificação](verification.log)

```sh
cd rodadas/09
lake env python3 ../30/recheck.py
```

Conferimos o repositório até a rodada 29, a árvore de fontes da Mathlib v4.8.0, o mural e as reduções do Left to Solve. As referências relevantes são os teoremas de imersão de Dross e Havet, o contraexemplo de Gutin e Hao e os totais da OEIS. A contribuição é a formalização, a contagem exata aplicada ao orçamento da árvore auxiliar e a classificação reproduzível. A busca não estabelece prioridade bibliográfica para as demais cotas.

**Próxima questão.** Das quatro classes de ordem sete que escapam aos dois critérios, duas são estrelas duplas com duas e três folhas nos centros, em orientações globalmente inversas. Estender o argumento por graus a estrelas duplas desbalanceadas é um próximo teste concreto. As outras duas são uma estrela com três folhas em cada sentido e uma árvore com dois centros separados por um vértice. Para um número arbitrário de vértices, continuam faltando uma construção que cubra todas as orientações ou um argumento alternativo quando o orçamento estoura.
