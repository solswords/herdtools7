var seed: integer = 1;
var shared: integer = seed;

func set_shared(x: integer)
begin
    shared = shared + x;
end;

func main() => integer
begin
    let x = 3;
    set_shared(8);
    return x + shared;
end;
