# Rodada 40 · Deixar folhas para o fim

Seja $T$ uma árvore orientada com $n\ge2$ vértices. Escolha $r$ folhas adjacentes ao mesmo vértice, todas com a seta no mesmo sentido. Todo torneio de ordem pelo menos $2n-2$ em que cada vértice tenha grau de entrada e de saída de pelo menos $n-r-1$ contém uma cópia de $T$. O enunciado de Sumner para torneios arbitrários continua sendo o alvo. [Prova em Lean](Sumner_DeferredLeaves.lean)

## Por que a construção funciona

Escolha, para o pai das folhas, um vértice $w$ com pelo menos $n-1$ vizinhos no sentido necessário. Ele existe pela contagem dos graus no torneio. Fixe a imagem do pai em $w$ e retire as $r$ folhas da árvore. Imersões sucessivas de conjuntos que contêm os pais dos seus vértices permitem colocar o restante da árvore uma aresta de cada vez. Quando faltam vértices, no máximo $n-r-2$ vizinhos do pai atual já estão ocupados. O próprio pai não ocupa vaga em sua vizinhança. Ao final, no máximo $n-r-1$ dos vizinhos reservados a partir de $w$ foram usados. Sobram ao menos $r$ para as folhas.

`grow_on` trata a imersão com raiz prescrita. `signed_at` mantém a imagem do pai e acrescenta as folhas com uma aplicação injetiva. `leaves` enuncia o resultado sobre os mesmos rótulos e a mesma relação de arestas da árvore de entrada. `extremes` permite juntar o caso de graus mínimos a dois certificados por pivô para os graus extremos.

É a especialização para folhas do argumento de florestas adiadas de Ahmet Tahir Mat. O caso de uma folha recupera o argumento de Reid e Wormald para torneios quase regulares. A contribuição desta rodada é a formalização. Reutilizamos a orientação de uma aresta, a seleção por graus e as representações `Rooting` e `SignedTree` do projeto. [Mat, seção 5](https://zenodo.org/records/24663659/files/sumner-n16.pdf?download=1) · [Reid e Wormald, referência e enunciado](https://dwest.web.illinois.edu/openp/univtourn.html)

Na pasta `rodadas/09`, execute `lake env python3 ../34/verify.py ../40`. O Lean 4.8.0 compilou a prova, conferiu os axiomas de quatro declarações e revalidou 1.575 declarações do projeto pelo núcleo. Apareceram apenas `propext`, `Classical.choice` e `Quot.sound`. A aplicação imediata são as 13 árvores de ordem 12 da rodada 38. [Auditoria](Sumner_Audit40.lean) · [Transcrição](verification.log)

Registro no Left to Solve como [nota pública 1235575](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1235574).
