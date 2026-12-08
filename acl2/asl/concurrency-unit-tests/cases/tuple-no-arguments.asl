func parts() => (integer, integer)
begin
    let local_value = 11;
    return (0, local_value);
end;

func main() => integer
begin
    var b: integer;
    (-, b) = parts();
    return b;
end;
